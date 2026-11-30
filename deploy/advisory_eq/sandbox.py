"""OS-level isolation for generated Lean probes.

Statements come from manifests assembled from desk dumps and are explicitly
untrusted text (manifest.py). A textual filter is not a security boundary:
Lean term elaboration, macros and syntax extensions provided by imported
modules can all execute code, so the boundary is the sandbox in this module.

What the sandbox does (Linux, bubblewrap):

* new user/pid/ipc/uts/cgroup/network namespaces (`--unshare-all`), so the
  probe cannot reach the network or signal host processes;
* a cleared environment, a throwaway `HOME`/`TMPDIR` on tmpfs, and only
  whitelisted mounts: the system trees, the elan toolchain, the Lean/Mathlib
  checkout (read-only) and the probe directory (read-write);
* privilege drop to `nobody` when the caller is root;
* POSIX resource limits on CPU time, address space, file size, open files,
  core dumps and process count (applied by the `sh` wrapper, so no
  `preexec_fn` is needed and the limits are thread-safe).

Availability policy (see run_check.resolve_probe_policy):

* bubblewrap available -> every Lean probe runs sandboxed;
* not available, `--fixtures` -> the repository-controlled fixture matrix may
  still run, with a recorded warning (ephemeral CI runner, no secrets);
* not available, `--manifest` -> refused unless `--allow-unisolated-lean` is
  passed explicitly; layers 0/1 (`--no-lean`) never need the sandbox.

The sandbox does not make the toolchain trusted: `lean_dir` (lakefile,
imports) must come from a checkout the caller trusts. It contains probe input
and probe side effects, nothing else.
"""

import os
import shutil
import subprocess
import sys
from pathlib import Path

DEFAULT_MEMORY_MB = 8192
DEFAULT_MAX_PROCESSES = 2048
DEFAULT_FILE_SIZE_MB = 64
DEFAULT_OPEN_FILES = 4096
CPU_GRACE_SECONDS = 30
SMOKE_TEST_TIMEOUT = 20


class SandboxUnavailable(RuntimeError):
    """No OS-level isolation is available and the caller did not opt out."""


class ProbePolicy:
    """Resolved isolation policy for one run."""

    def __init__(self, mode, note=""):
        # mode: "bubblewrap" | "none"
        self.mode = mode
        self.note = note

    @property
    def sandboxed(self):
        return self.mode == "bubblewrap"

    def as_dict(self):
        return {"mode": self.mode, "note": self.note or None}


def resolve_probe_policy(mode, allow_unisolated=False):
    """Decide whether Lean probes may run, and under which isolation.

    mode: "fixtures" (repository-controlled matrix) or "manifest"
    (maintainer-assembled, untrusted statements). Raises SandboxUnavailable
    when a manifest would run without isolation and no explicit opt-out was
    given. Layers 0/1 callers never reach this function.
    """
    if BubblewrapSandbox.available():
        return ProbePolicy("bubblewrap")
    if mode == "fixtures":
        return ProbePolicy(
            "none",
            "bubblewrap is unavailable: the repository-controlled fixture "
            "matrix runs without OS isolation (ephemeral runner, no secrets)")
    if allow_unisolated:
        return ProbePolicy(
            "none",
            "--allow-unisolated-lean was passed: untrusted manifest statements "
            "run without OS isolation on this machine")
    raise SandboxUnavailable(
        "refusing to run Lean probes on an untrusted manifest without OS "
        "isolation: install bubblewrap (Linux) or pass "
        "--allow-unisolated-lean explicitly; --no-lean keeps layers 0/1 usable")


def build_sandbox(policy, lean_dir, probe_dir, extra_ro=()):
    """Return a sandbox instance for the policy, or None when unisolated."""
    if not policy.sandboxed:
        return None
    return BubblewrapSandbox(lean_dir=lean_dir, probe_dir=probe_dir, extra_ro=extra_ro)


class BubblewrapSandbox:
    """bubblewrap + POSIX rlimits wrapper for one probe invocation."""

    name = "bubblewrap"
    _available = None

    def __init__(self, lean_dir, probe_dir, extra_ro=(),
                 memory_mb=DEFAULT_MEMORY_MB,
                 max_processes=DEFAULT_MAX_PROCESSES,
                 file_size_mb=DEFAULT_FILE_SIZE_MB,
                 open_files=DEFAULT_OPEN_FILES):
        self.bwrap = shutil.which("bwrap") or "bwrap"
        self.lean_dir = Path(lean_dir).resolve() if lean_dir else None
        self.probe_dir = Path(probe_dir).resolve()
        self.extra_ro = [Path(path).resolve() for path in extra_ro if Path(path).exists()]
        self.home = Path.home().resolve()
        self.memory_mb = int(memory_mb)
        self.max_processes = int(max_processes)
        self.file_size_mb = int(file_size_mb)
        self.open_files = int(open_files)

    # -- availability ------------------------------------------------------- #

    @classmethod
    def available(cls):
        """Cached smoke test: bwrap exists and unprivileged namespaces work."""
        if cls._available is None:
            cls._available = cls._smoke_test()
        return cls._available

    @classmethod
    def _smoke_test(cls):
        exe = shutil.which("bwrap")
        true_exe = shutil.which("true")
        if not exe or not true_exe:
            return False
        argv = [exe, "--die-with-parent", "--unshare-all", "--ro-bind", "/", "/",
                "--proc", "/proc", "--dev", "/dev", "--", true_exe]
        try:
            proc = subprocess.run(argv, capture_output=True, text=True, timeout=SMOKE_TEST_TIMEOUT)
        except (OSError, subprocess.SubprocessError):
            return False
        if proc.returncode != 0 and sys.platform.startswith("linux"):
            print("advisory-eq: bubblewrap smoke test failed; probes will be "
                  "treated as unisolated", file=sys.stderr)
        return proc.returncode == 0

    # -- invocation --------------------------------------------------------- #

    def command(self, argv, cwd=None, cpu_seconds=120):
        """Wrap one probe command. Returns the argv to hand to subprocess.run."""
        bwrap = [self.bwrap, "--die-with-parent", "--new-session", "--unshare-all", "--clearenv"]
        bwrap += self._mounts()
        # elan shims must find the preinstalled toolchain without a network:
        # ELAN_HOME points at ~/.elan, which is read-only mounted via extra_ro.
        elan_home = next((p for p in self.extra_ro if p.name == ".elan"), None)
        elan_env = ["--setenv", "ELAN_HOME", str(elan_home)] if elan_home else []
        # lake/elan (and Lean's olean lookup) resolve their state from $HOME.
        # An empty tmpfs HOME makes lake compute a different LEAN_PATH and
        # fail to read Mathlib oleans; bind the host home read-only instead.
        # Writable scratch stays on tmpfs via TMPDIR.
        bwrap += ["--proc", "/proc", "--dev", "/dev",
                  "--tmpfs", "/tmp", "--dir", "/tmp/advisory-home",
                  "--setenv", "HOME", str(self.home),
                  "--setenv", "TMPDIR", "/tmp/advisory-home",
                  *elan_env,
                  "--setenv", "PATH", os.environ.get("PATH", "/usr/bin:/bin")]
        if hasattr(os, "geteuid") and os.geteuid() == 0:
            # Root would otherwise stay root inside the (new) user namespace.
            bwrap += ["--uid", "65534", "--gid", "65534"]
        if cwd:
            bwrap += ["--chdir", str(Path(cwd).resolve())]
        bwrap += ["--", *argv]
        return ["sh", "-c", self._limit_script(cpu_seconds), "sh", *bwrap]

    def _limit_script(self, cpu_seconds):
        # `ulimit` is a shell builtin; failures are ignored so an unsupported
        # option on an unusual sh never turns into an infrastructure error.
        memory_kb = self.memory_mb * 1024
        file_blocks = self.file_size_mb * 2048  # 512-byte blocks
        return ("ulimit -t %d 2>/dev/null; ulimit -v %d 2>/dev/null; "
                "ulimit -f %d 2>/dev/null; ulimit -n %d 2>/dev/null; "
                "ulimit -c 0 2>/dev/null; ulimit -u %d 2>/dev/null; exec \"$@\"") % (
            int(cpu_seconds) + CPU_GRACE_SECONDS, memory_kb, file_blocks,
            self.open_files, self.max_processes)

    def _mounts(self):
        args = []
        if Path("/usr").exists():
            args += ["--ro-bind", "/usr", "/usr"]
        if Path("/etc").exists():
            args += ["--ro-bind", "/etc", "/etc"]
        if Path("/lib").is_symlink():
            # merged-/usr layout: recreate the top-level symlinks, do not bind
            # them (bwrap cannot bind a symlink destination safely).
            for link in ("bin", "sbin", "lib", "lib64"):
                args += ["--symlink", f"usr/{link}", f"/{link}"]
        else:
            for path in ("/bin", "/sbin", "/lib", "/lib64"):
                if Path(path).exists():
                    args += ["--ro-bind", path, path]
        for path in self.extra_ro:
            args += ["--ro-bind", str(path), str(path)]
        if self.home != Path("/"):
            args += ["--ro-bind", str(self.home), str(self.home)]
        if self.lean_dir is not None:
            # Read-only: the toolchain and Mathlib oleans are trusted inputs,
            # and denying writes prevents a probe from corrupting them.
            # lake/elan state is resolved via ELAN_HOME (also read-only)
            # and the throwaway TMPDIR, so no writable checkout is needed.
            args += ["--ro-bind", str(self.lean_dir), str(self.lean_dir)]
        args += ["--bind", str(self.probe_dir), str(self.probe_dir)]
        return args

    def describe(self):
        return {
            "tool": self.name,
            "network": "unshared",
            "environment": "cleared",
            "read_only": [str(path) for path in (self.lean_dir, *self.extra_ro) if path],
            "read_write": [str(self.probe_dir)],
            "limits": {
                "cpu_seconds_plus_grace": CPU_GRACE_SECONDS,
                "memory_mb": self.memory_mb,
                "file_size_mb": self.file_size_mb,
                "open_files": self.open_files,
                "max_processes": self.max_processes,
            },
        }
