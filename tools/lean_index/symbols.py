"""Index explicit cross-module Lean theorem mentions in a local public checkout.

This lexical approximation never runs Lean or fetches a verification index.
See SYMBOLS.md for coverage, formats and examples.
"""
from __future__ import annotations

import argparse
import csv
import gzip
import hashlib
import io
import json
import re
import sys
from collections import Counter, defaultdict
from contextlib import contextmanager
from dataclasses import dataclass
from pathlib import Path


def source_files(repo: Path, altcase: Path | None):
    # Windows Path equality folds case. Keep module identities as exact strings.
    paths = {}
    for checkout in [repo] + ([altcase] if altcase is not None else []):
        root = checkout / "lean"
        sources = root / "Conjectures"
        if not sources.is_dir():
            raise ValueError(f"Missing source directory: {sources}")
        for path in sources.rglob("*.lean"):
            if path.suffix != ".lean" or not path.is_file():
                continue
            if path.is_symlink():
                raise ValueError(f"Expected a regular source file: {path}")
            module = ".".join(path.relative_to(root).with_suffix("").parts)
            if module in paths:
                raise ValueError(f"Duplicate source path for {module}")
            paths[module] = path
    if not paths:
        raise ValueError("No Lean sources under lean/Conjectures")
    return dict(sorted(paths.items()))


def filename(module: str) -> str:
    return "lean/" + module.replace(".", "/") + ".lean"


# Keep positions and newlines stable, also for nested docs and multiline strings.
START = re.compile(r'''/-|--|«|r(?<![\w']r)\#*"|"|'(?<![\w']')(?:\\.|[^'\\\n])' ''', re.X)
NEST = re.compile(r"/-|-/")
STR_END = re.compile(r'\\.|"', re.S)


def mask(text: str) -> str:
    """Blank out comments and string/character literals, retaining line numbers."""
    pieces, offset = [], 0
    while m := START.search(text, offset):
        token, start, end = m.group(), m.start(), m.end()
        if token == "«":
            # Delimiters inside a quoted identifier are literal.
            until = text.find("»", end)
            if until != -1:
                pieces.append(text[offset:until + 1])
                offset = until + 1
                continue
        if token == "/-":
            depth = 1
            while depth:
                nested = NEST.search(text, end)
                if nested is None:
                    end = len(text)
                    break
                depth += 1 if nested.group() == "/-" else -1
                end = nested.end()
        elif token == "--":
            end = text.find("\n", end)
            if end == -1:
                end = len(text)
        elif token.startswith("r"):
            tail = '"' + token[1:-1]
            until = text.find(tail, end)
            end = len(text) if until < 0 else until + len(tail)
        elif token == '"':
            while True:
                part = STR_END.search(text, end)
                if part is None:
                    end = len(text)
                    break
                end = part.end()
                if part.group() == '"':
                    break
        pieces.extend((text[offset:start], re.sub(r"[^\n]", " ", text[start:end])))
        offset = end
    return "".join(pieces) + text[offset:]


PART = r"(?:«[^»\n]+»|[^\W\d][\w'!?\u0300-\u036f]*)"
NAME = rf"{PART}(?:\.{PART})*"
TOKEN = re.compile(NAME)
IMPORT = re.compile(rf"^(?:(?:public|meta|private|all)\s+)*import\s+(?:all\s+)?({NAME})")
WRAPPED = re.compile(r"(?:(?:public|meta|private|all)\s+)*import(?:\s+all)?")
ATTR = re.compile(r"^(?:@\[(?:[^\[\]]|\[[^\]]*\])*\]\s*)+")
DECL = re.compile(
    rf"^((?:(?:private|protected|public|noncomputable|unsafe|partial|meta|local|scoped)\s+)*)"
    rf"(theorem|lemma|def|axiom|abbrev|opaque|inductive|structure|class|instance)\s+({NAME})"
)
SCOPE = re.compile(rf"^(?:(?:noncomputable|public|private|meta)\s+)*(section|namespace|mutual|end)\b(?:\s+({NAME}))?")
COMPONENT = re.compile(PART)


def qualify(ns: str, name: str) -> str:
    if name.startswith("_root_."):
        return name[7:]
    return (ns + "." if ns else "") + name


@dataclass(frozen=True, slots=True)
class Decl:
    mod: str
    line: int
    name: str
    kind: str
    private: bool
    protected: bool

    @property
    def lemma(self):
        return self.kind in {"lemma", "theorem"}


class Scope:
    """Only permanent, unqualified opens. Omit temporary and selective opens."""
    def __init__(self):
        self.ns = ""
        self.opens = ()
        self.public = True
        self.stack = []

    def step(self, line):
        if line == "module":
            self.public = False
            return True
        if scope := SCOPE.match(line):
            kind, name = scope.groups()
            parts = COMPONENT.findall(name) if name and kind != "mutual" else [None]
            if kind == "end":
                for _ in parts:
                    if self.stack:
                        self.ns, self.opens, self.public = self.stack.pop()
            elif kind == "namespace" and name:
                for part in parts:
                    self.stack.append((self.ns, self.opens, self.public))
                    self.ns = qualify(self.ns, part)
            else:
                for _ in parts:
                    self.stack.append((self.ns, self.opens, self.public))
                if "private" in line.split():
                    self.public = False
                elif "public" in line.split():
                    self.public = True
            return True
        if line.startswith("open "):
            opens = line.split()[1:]
            if opens and all(TOKEN.fullmatch(n) for n in opens) and not (
                {"in", "scoped", "hiding", "renaming"} & set(opens)
            ):
                self.opens = tuple(dict.fromkeys(self.opens + tuple(opens)))
            return True
        return False


def scan(module, code):
    """Yield imported module names and named declarations in masked source."""
    scope = Scope()
    modifiers = []
    continued = False
    for line_number, line in enumerate(code.splitlines(), 1):
        line = line.strip()
        if not line:
            continue
        if continued:
            line = "import " + line
            continued = False
        # Check continuations first, so "import all" never treats "all" as a module.
        if line.endswith(("import", "all")) and WRAPPED.fullmatch(line):
            continued = True
            continue
        if match := IMPORT.match(line):
            yield match.group(1)
            continue
        if scope.step(line):
            modifiers = []
            continue
        line = ATTR.sub("", line)
        if line in ("private", "protected", "public", "noncomputable"):
            modifiers.append(line)
            continue
        if not line:
            continue
        if match := DECL.match(line):
            mods, kind, name = match.groups()
            modifiers.extend(mods.split())
            yield Decl(module, line_number, qualify(scope.ns, name), kind,
                       "private" in modifiers or (not scope.public and "public" not in modifiers),
                       "protected" in modifiers)
        modifiers = []


def closure(mod, direct):
    """Materialize only one sparse closure at a time for large archives."""
    seen, todo = set(), list(direct[mod])
    while todo:
        p = todo.pop()
        if p in seen:
            continue
        seen.add(p)
        todo.extend(direct[p])
    if mod in seen:
        raise ValueError(f"Import cycle at {mod}")
    return seen


def prefixes(ns):
    while ns:
        yield ns
        ns = ns.rpartition(".")[0]
    yield ""


def resolve(token, scope, visible):
    """Resolve only a single plausible source-level name, not Lean elaboration."""
    if token.startswith("_root_."):
        d = visible.get(token[7:])
        return (d, "root") if d else (None, "multiple" if d is False else "")
    matches = {}
    for ns in prefixes(scope.ns):
        d = visible.get(qualify(ns, token))
        if d is False:
            return None, "multiple"
        if d:
            matches[d] = "ns" if ns else ("full" if "." in token else "global")
    for opened in scope.opens:
        d = visible.get(qualify(opened, token))
        if d is False:
            return None, "multiple"
        if d and not d.protected:
            matches.setdefault(d, "open")
    if len(matches) == 1:
        return next(iter(matches.items()))
    return None, "multiple" if matches else ""


BINDER = re.compile(rf"\b(?:have|let|suffices|intro|obtain|fun)\s+({PART})|[\(\{{⦃]\s*({PART})\s*:")
STOP = re.compile(r"^(?:#|@\[|(?:macro|syntax|elab|example|variable|set_option|attribute|export|notation|infix|initialize)\b)")
DELIMS = re.compile(r":=|[()\[\]{}⟨⟩⦃⦄]|(?<!\w)(?:letI?|haveI?)\b")
KEYWORDS = set("by exact apply simp simpa intro intros cases rw rfl refl ext funext change show unfold "
               "refine calc have let fun first constructor classical trivial assumption done use "
               "left right repeat all_goals case obtain induction clear skip congr dsimp subst "
               "rename_i omega grind ring nlinarith linarith positivity decide aesop".split())


def uses(code, decls, visible, terminals, stats):
    """Only count tokens within named declaration bodies."""
    scope = Scope()
    caller, started = None, False
    bound = set()
    for num, text in enumerate(code.splitlines(), 1):
        line = text.strip()
        if not line:
            continue
        if line.startswith(("set_option ", "open ")) and line.endswith(" in"):
            continue
        if scope.step(line):
            caller = None
            continue
        if num in decls:
            caller = decls[num]
            started = False
            depth = pending_let = 0
            bound = set()
        elif STOP.match(line):
            caller = None
            continue
        if caller is None:
            continue
        bound.update(a or b for a, b in BINDER.findall(line))
        if not started:
            for sep in DELIMS.finditer(line):
                ch = sep.group()
                if ch in "([{⟨⦃":
                    depth += 1
                elif ch in ")]}⟩⦄":
                    depth = max(0, depth - 1)
                elif depth == 0:
                    if ch != ":=":
                        pending_let += 1
                    elif pending_let:
                        pending_let -= 1
                    else:
                        line = line[sep.end():]
                        started = True
                        break
            if not started:
                continue
        for match in TOKEN.finditer(line):
            tok = match.group()
            if tok in KEYWORDS or tok.rpartition(".")[2] not in terminals:
                continue
            if tok in bound or (match.start() and line[match.start() - 1] in ("'", ".", "`")):
                stats["binder_or_quotation"] += 1
                continue
            target, mode = resolve(tok, scope, visible)
            if target is None:
                stats[mode or "unresolved"] += 1
                continue
            if target.mod == caller.mod:
                stats["local_module"] += 1
                continue
            if not target.lemma or target.private:
                continue
            stats[mode] += 1
            yield caller, num, target, mode, tok


class Visible:
    """Cache only the names actually looked up in an import closure."""
    def __init__(self, names, reach, decls, stats):
        self.names = names
        self.reach = reach
        self.stats = stats
        self.cache = {d.name: d for d in decls.values()}

    def get(self, key):
        if key in self.cache:
            return self.cache[key]
        item = self.names.get(key)
        if item is None:
            return None
        if isinstance(item, Decl):
            return item if item.mod in self.reach else None
        found = [d for d in item if d.mod in self.reach]
        if len(found) > 1:
            self.stats["duplicate_fqn_lookups"] += 1
        self.cache[key] = found[0] if len(found) == 1 else (False if found else None)
        return self.cache[key]


@contextmanager
def compressed_table(path, header):
    # Omit timestamps and filenames from gzip headers. CSV controls newlines.
    with path.open("wb") as raw, gzip.GzipFile(
        filename="", fileobj=raw, mode="wb", compresslevel=2, mtime=0
    ) as sink:
        with io.TextIOWrapper(sink, encoding="utf-8", newline="") as fp:
            writer = csv.writer(fp)
            writer.writerow(header.split())
            yield writer


def table(path, header, rows):
    with path.open("w", encoding="utf-8-sig", newline="") as fp:
        writer = csv.writer(fp)
        writer.writerow(header.split())
        writer.writerows(rows)


def registry(repo, stats):
    """Join only unique task IDs and modules whose registered file also agrees."""
    tasks = []
    for name in ("gaps", "problems"):
        path = repo / "research" / f"{name}.json"
        if not path.is_file():
            continue
        raw = path.read_bytes()
        stats[f"{name}_sha256"] = hashlib.sha256(raw).hexdigest()
        data = json.loads(raw)
        desks = {"goldbach": data} if name == "gaps" else data
        for desk, content in desks.items():
            for task in content.get("gaps", []):
                mod, task_id = task.get("module"), task.get("id")
                stats["registry_rows"] += 1
                if not mod or not task_id or not isinstance(task.get("statement"), str):
                    stats["registry_incomplete"] += 1
                    continue
                digest = hashlib.sha256(task["statement"].encode("utf-8")).hexdigest()
                tasks.append((mod, task.get("file"), desk, task_id, digest))
    modules = Counter(row[0] for row in tasks)
    ids = Counter(row[3] for row in tasks)
    entries = {}
    for mod, entry, desk, task_id, digest in tasks:
        if filename(mod) != entry or modules[mod] != 1 or ids[task_id] != 1:
            stats["registry_conflicts"] += 1
            continue
        entries[mod] = desk, task_id, digest
    return entries


def read_verified(path, stats):
    if path is None:
        return None
    raw = path.read_bytes()
    index = json.loads(raw)
    if not isinstance(index, dict) or any(
        not isinstance(digest, str) or not re.fullmatch(r"[0-9a-f]{64}", digest)
        for digest in index.values()
    ):
        raise ValueError("Expected verified imports as a module-to-SHA256 JSON object")
    stats["index_modules"] = len(index)
    stats["index_sha256"] = hashlib.sha256(raw).hexdigest()
    return index


def source_status(mod, digest, verified):
    if verified is None:
        return "unread"
    if mod not in verified:
        return "absent"
    return "match" if digest == verified[mod] else "mismatch"


def gold(mod):
    return mod.startswith("Conjectures.Goldbach.")


def index_sources(files, altcase, verified, stats, declarations):
    direct, names, status, entries = {}, {}, {}, {}
    terminals, digests = set(), {}
    manifest = hashlib.sha256()
    for i, (mod, path) in enumerate(files.items(), 1):
        if i % 10000 == 0:
            print("Indexing", i, flush=True)
        raw = path.read_bytes()
        digest = hashlib.sha256(raw).hexdigest()
        digests[mod] = digest
        manifest.update(f"{digest}  {filename(mod)}\n".encode("utf-8"))
        state = source_status(mod, digest, verified)
        status[mod] = state
        stats["file_" + state] += 1
        if altcase is not None and path.is_relative_to(altcase / "lean"):
            stats["altcase_" + state] += 1
        if gold(mod):
            stats["gold_file_" + state] += 1
        direct[mod] = set()
        for item in scan(mod, mask(raw.decode("utf-8-sig"))):
            if isinstance(item, str):
                if item in files:
                    direct[mod].add(item)
                elif item.startswith("Conjectures."):
                    stats["missing_local_imports"] += 1
                continue
            if item.lemma:
                stats[item.kind] += 1
                if gold(mod):
                    stats["gold_" + item.kind] += 1
                if item.private:
                    stats["private"] += 1
                    if gold(mod):
                        stats["gold_private"] += 1
                else:
                    declarations.writerow((mod, filename(mod), item.line, item.kind, item.name,
                                           int(item.protected), int(item.name == mod), state, digest))
                    terminals.add(item.name.rpartition(".")[2])
                    if item.name == mod:
                        entries[mod] = item
            # Non-theorem declarations can shadow a target. Keep them for lookup.
            if item.private:
                continue
            old = names.get(item.name)
            if old is None:
                names[item.name] = item
            elif isinstance(old, Decl):
                names[item.name] = [old, item]
            else:
                old.append(item)

    stats["source_manifest_sha256"] = manifest.hexdigest()
    stats["files"] = len(files)
    stats["extra_case_variants"] = len(files) - len({m.casefold() for m in files})
    stats["entry_symbols"] = len(entries)
    stats["gold_entry_symbols"] = sum(gold(m) for m in entries)
    stats["local_imports"] = sum(map(len, direct.values()))
    stats["public"] = stats["theorem"] + stats["lemma"] - stats["private"]
    stats["duplicate_public_symbols"] = sum(
        isinstance(ds, list) and sum(d.lemma for d in ds) > 1 for ds in names.values())
    stats["gold_duplicate_public_symbols"] = sum(
        isinstance(ds, list) and sum(d.lemma and gold(d.mod) for d in ds) > 1 for ds in names.values())
    return direct, names, status, entries, terminals, digests


@dataclass(slots=True)
class Counts:
    modules: int = 0
    callers: int = 0
    tokens: int = 0
    direct_modules: int = 0
    full: int = 0
    ns: int = 0
    opened: int = 0
    global_: int = 0
    full_modules: int = 0
    gold_modules: int = 0
    matched_modules: int = 0
    gold_tokens: int = 0


def count_hits(files, direct, names, status, terminals, digests, stats, hits):
    counts = defaultdict(Counts)
    for i, (mod, path) in enumerate(files.items(), 1):
        if i % 10000 == 0:
            print("Reading", i, flush=True)
        if not direct[mod]:
            continue
        raw = path.read_bytes()
        if hashlib.sha256(raw).hexdigest() != digests[mod]:
            raise ValueError(f"Source changed between passes: {mod}")
        code = mask(raw.decode("utf-8-sig"))
        decls = {d.line: d for d in scan(mod, code) if isinstance(d, Decl)}
        visible = Visible(names, closure(mod, direct), decls, stats)
        # Hits arrive in source order. Track the last caller of each target.
        prev, explicit = {}, set()
        for caller, num, d, mode, tok in uses(code, decls, visible, terminals, stats):
            c = counts[d]
            via = "direct" if d.mod in direct[mod] else "transitive"
            if d not in prev:
                c.modules += 1
                c.direct_modules += via == "direct"
                c.gold_modules += gold(mod)
                c.matched_modules += status[mod] == "match" and status[d.mod] == "match"
            if prev.get(d) != caller.line:
                c.callers += 1
                prev[d] = caller.line
            c.tokens += 1
            if mode in ("full", "root"):
                c.full += 1
                if d not in explicit:
                    c.full_modules += 1
                    explicit.add(d)
            elif mode == "ns":
                c.ns += 1
            elif mode == "open":
                c.opened += 1
            elif mode == "global":
                c.global_ += 1
            c.gold_tokens += gold(mod)
            stats[via + "_hits"] += 1
            if gold(mod) and gold(d.mod):
                stats["gold_" + via + "_hits"] += 1
            hits.writerow((d.name, d.mod, d.line, mod, caller.name, caller.line, num, via, mode, tok))
        if prev:
            stats["consumers"] += 1
    return counts


def analyze(repo: Path, out: Path, altcase: Path | None = None, verified: Path | None = None):
    files = source_files(repo, altcase)
    stats = Counter()
    index = read_verified(verified, stats)
    tasks = registry(repo, stats)
    out.mkdir(parents=True, exist_ok=True)
    print("Scanning", len(files), "files", flush=True)
    header = "module file line kind symbol protected entry source_status source_sha256"
    with compressed_table(out / "declarations.csv.gz", header) as declarations:
        direct, names, status, entries, terminals, digests = index_sources(
            files, altcase, index, stats, declarations)
    del index
    header = "symbol origin line module caller caller_line use_line via resolution token"
    with compressed_table(out / "hits.csv.gz", header) as hits:
        counts = count_hits(files, direct, names, status, terminals, digests, stats, hits)
    del names, terminals, direct, digests

    registered = sorted(entries.keys() & tasks.keys())
    stats["entry_with_task"] = len(registered)
    stats["gold_entry_with_task"] = sum(gold(m) for m in registered)
    rank = sorted(counts, key=lambda d: (-counts[d].modules, -counts[d].tokens, d.name, d.mod))
    header = ("symbol origin line kind modules callers tokens direct_modules full ns open global "
              "full_modules gold_modules matched_modules gold_tokens source_status desk task statement_sha256")
    zero = Counts()

    def row(d):
        identity = tasks.get(d.mod, ("", "", "")) if d.name == d.mod else ("", "", "")
        c = counts.get(d, zero)
        return (d.name, d.mod, d.line, d.kind, c.modules, c.callers, c.tokens, c.direct_modules,
                c.full, c.ns, c.opened, c.global_, c.full_modules, c.gold_modules,
                c.matched_modules, c.gold_tokens, status[d.mod], *identity)

    table(out / "ranking.csv", header, map(row, rank))
    table(out / "entries.csv", header, (row(entries[m]) for m in registered))
    stats["reused_symbols"] = len(rank)
    stats["origin_modules"] = len({d.mod for d in rank})
    stats["hits"] = sum(c.tokens for c in counts.values())
    stats["gold_reused_symbols"] = sum(gold(d.mod) and counts[d].gold_modules > 0 for d in rank)
    stats["gold_internal_hits"] = sum(c.gold_tokens for d, c in counts.items() if gold(d.mod))
    table(out / "stats.csv", "metric value", sorted(stats.items()))
    return stats


def find(out, symbol, origin, limit):
    """Stream exact matches, retaining source identities for repeated names."""
    found = False
    with gzip.open(out / "declarations.csv.gz", "rt", encoding="utf-8", newline="") as fp:
        for row in csv.DictReader(fp):
            if row["symbol"] == symbol and (not origin or row["module"] == origin):
                found = True
                print(f"{row['file']}:{row['line']}  {row['kind']} {symbol}  [{row['source_status']}]")
    if not found:
        print(f"No indexed declaration: {symbol}", file=sys.stderr)
        return 1
    if not limit:
        return 0
    with gzip.open(out / "hits.csv.gz", "rt", encoding="utf-8", newline="") as fp:
        for row in csv.DictReader(fp):
            if row["symbol"] != symbol or (origin and row["origin"] != origin):
                continue
            print(f"{filename(row['module'])}:{row['use_line']}  {row['caller']} -> "
                  f"{row['origin']}:{row['line']}  [{row['via']}, {row['resolution']}]")
            limit -= 1
            if limit == 0:
                break
    return 0


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True, help="CSV directory to write or search")
    parser.add_argument("--repo", type=Path, help="public checkout containing lean/Conjectures (default: .)")
    parser.add_argument("--altcase", type=Path, help="supplementary checkout containing lean/Conjectures")
    parser.add_argument("--verified", type=Path, help="optional local verified-imports.json")
    parser.add_argument("--find", metavar="SYMBOL", help="search existing output for an exact declaration name")
    parser.add_argument("--origin", help="limit --find to one source module")
    parser.add_argument("--limit", type=int, help="maximum use sites for --find (default: 10, 0 for declarations)")
    args = parser.parse_args(argv)
    try:
        if args.find is not None:
            if args.repo or args.altcase or args.verified:
                parser.error("--find reads existing output. Omit the source options.")
            if args.limit is not None and args.limit < 0:
                parser.error("--limit must be nonnegative")
            return find(args.out, args.find, args.origin, 10 if args.limit is None else args.limit)
        if args.origin or args.limit is not None:
            parser.error("--origin and --limit require --find")
        stats = analyze(args.repo or Path("."), args.out, args.altcase, args.verified)
        print(f"{stats['public']} public declarations, {stats['hits']} candidate uses")
        return 0
    except (OSError, ValueError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    raise SystemExit(main())
