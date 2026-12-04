"""Exercise structural cut checks with the native driver and its matching Lean policy."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def check(driver, policy, root):
    toolchain = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    statement = "let n : Nat := 0; n = n"
    (root / "expected").write_text(statement)
    baseline = {"identity": hashlib.sha256(b"Init reduction fixture").hexdigest(),
                "modules": ["Init"], "search_path": []}
    cases = [
        ("Valid", "(2 : Nat) = 2", statement, None),
        ("FalseChild", "False", statement, "reduce-child"),
        ("DifferentConclusion", "(2 : Nat) = 2", "(0 : Nat) = 0", "reduce-conclusion"),
    ]
    for name, first, conclusion, refusal in cases:
        module = "Conjectures.Cuts." + name
        source = root / (module.replace(".", "/") + ".lean")
        source.parent.mkdir(parents=True, exist_ok=True)
        source.write_text(f"theorem {module} (_ : {first}) (_ : (3 : Nat) = 3) : ({conclusion}) := rfl\n")
        artifact = source.with_suffix(".olean")
        subprocess.run([toolchain / "bin/lean", f"--root={root}", "-o", artifact, source], check=True)
        inputs = {"baseline": baseline, "targets": [module], "modules": [{
            "name": module, "path": str(artifact), "sha256": [hashlib.sha256(artifact.read_bytes()).hexdigest()]}]}
        manifest = root / "modules.json"
        manifest.write_text(json.dumps(inputs))
        requests = root / "requests.jsonl"
        requests.write_text(json.dumps({"id": name, "theorem": module, "kind": "reduce"}) + "\n")
        result = subprocess.run(
            [driver, "--authority", manifest, "--toolchain-dir", Path.cwd(), "--input-dir", root,
             "--requests", requests, root / "store"], env=dict(os.environ, LECK_WORKER=str(policy)),
            capture_output=True, text=True, timeout=60)
        assert result.returncode == (1 if refusal else 0), (name, result.stdout, result.stderr)
        _, row = map(json.loads, result.stdout.splitlines())
        assert row["id"] == name
        report = row["report"]
        if refusal:
            assert report["outcome"] == "rejected" and report["reason"].startswith(f"REJECTED ({refusal}):"), report
        else:
            assert report["code"] == "matched" and report["matches_goal"] is True, report

    (root / "expected").write_text("MissingCatalogueConstant")
    failed = subprocess.run(result.args, env=dict(os.environ, LECK_WORKER=str(policy)),
                            capture_output=True, text=True, timeout=60)
    row = json.loads(failed.stdout.splitlines()[-1])
    assert failed.returncode == 2 and row["id"] == name
    assert row["report"]["outcome"] == "incomplete" and row["report"]["code"] == "reference_goal_error"
    assert row["report"]["stage"] == "goal"
    assert "MissingCatalogueConstant" in row["report"]["reason"]


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        check(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), Path(temp))
