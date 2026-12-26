"""Index explicit Lean imports in a clean public checkout, without Lean or Lake."""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import os
import re
import stat
import sys
import tomllib
from collections import Counter, defaultdict, deque
from functools import partial
from pathlib import Path


TOKEN = re.compile(r"(?:«[^»\n]+»|[\w'][\w']*)(?:\.(?:«[^»\n]+»|[\w'][\w']*))*")
TRIVIA = re.compile(r"\s+|--[^\n]*")
COMMENT = re.compile(r"/-|-/")
# This one vendored directory is part of the public source snapshot.
PUBLIC_PACKAGES = "lean/Migrated/abc/.lean-packages"


def tokens(text):
    """Only lex the header. Nested block and line comments are trivia."""
    i = 0
    while i < len(text):
        skip = TRIVIA.match(text, i)
        if skip:
            i = skip.end()
            continue
        if text.startswith("/-", i):
            i += 2
            depth = 1
            while depth:
                marker = COMMENT.search(text, i)
                if not marker:
                    raise ValueError("unfinished comment in header")
                i = marker.end()
                depth += 1 if marker[0] == "/-" else -1
            continue
        term = TOKEN.match(text, i)
        if not term:
            yield text[i], i
            return
        yield term[0], i
        i = term.end()


def header(text):
    """Return (list of explicit module names, first non-header token).

    A file with imports and no other tokens is a pure forwarder. This
    deliberately excludes files containing options, commands and declarations.
    """
    stream = tokens(text)
    term = next(stream, None)
    imports = []
    for opt in ("module", "prelude"):
        if term and term[0] == opt:
            term = next(stream, None)
    while term:
        first = term
        while term and term[0] in {"public", "meta", "private"}:
            term = next(stream, None)
        if not term or term[0] != "import":
            return imports, first[0]
        term = next(stream, None)
        if term and term[0] == "all":
            term = next(stream, None)
        if not term or not TOKEN.fullmatch(term[0]):
            raise ValueError("missing imported module name at offset %d" % first[1])
        imports.append(term[0])
        term = next(stream, None)
    return imports, ""


def topo(edges):
    """Order source -> dependency. Stop on cycles instead of losing nodes."""
    incoming = [0] * len(edges)
    for row in edges:
        for dep in row:
            incoming[dep] += 1
    queue = deque(i for i, count in enumerate(incoming) if not count)
    result = []
    while queue:
        i = queue.popleft()
        result.append(i)
        for dep in edges[i]:
            incoming[dep] -= 1
            if not incoming[dep]:
                queue.append(dep)
    if len(result) != len(edges):
        raise ValueError("cycle or import resolution error at %r" %
                         [i for i, x in enumerate(incoming) if x][:12])
    return result


def propagate(edges, order, seeds, stop=None, width=2048):
    """Count distinct seeds reaching each vertex, excluding self.

    Split source IDs into bounded batches to cap memory. Each bit represents
    one file, so all paths from that file coalesce before counting. A vertex
    in stop remains a legal dependency, but never forwards the mask onward.
    """
    n = len(edges)
    out = [0] * n
    for start in range(0, len(seeds), width):
        masks = [0] * n
        for bit, i in enumerate(seeds[start:start+width]):
            masks[i] = 1 << bit
            out[i] -= 1
        for i in order:
            mask = masks[i]
            if not mask:
                continue
            masks[i] = 0
            out[i] += mask.bit_count()
            if stop is None or not stop[i]:
                for dep in edges[i]:
                    masks[dep] |= mask
    return out


def rev_edges(edges):
    reverse = [[] for _ in edges]
    for i, row in enumerate(edges):
        for dep in row:
            reverse[dep].append(i)
    return reverse


def reached(edges, target, stop=None):
    """Independent queue-based check, returns shortest distance to each ID."""
    dist = {target: 0}
    queue = deque([target])
    while queue:
        i = queue.popleft()
        for nxt in edges[i]:
            if nxt in dist or (stop is not None and stop[nxt]):
                continue
            dist[nxt] = dist[i] + 1
            queue.append(nxt)
    del dist[target]
    return dist


def write_csv(directory, suffix, fields, rows):
    out = directory / ("02-" + suffix + ".csv")
    if out.is_symlink():
        raise ValueError(f"Output file is a symlink: {out.name}")
    with out.open("w", encoding="utf-8-sig", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(fields.split())
        w.writerows(rows)


def reject_link(path):
    # On Windows, os.walk can enter directory junctions even with followlinks=False.
    if path.is_symlink() or (os.name == "nt" and
            path.lstat().st_file_attributes & stat.FILE_ATTRIBUTE_REPARSE_POINT):
        raise ValueError("Source tree contains a symlink or junction")


def sources(repo, altcase, out, include_other):
    """Use exact relative strings for identity even on case-insensitive volumes."""
    def fail(error):
        raise error

    seen = set()
    for root in (repo, altcase):
        if root is None:
            continue
        community = root / "lean" / "Conjectures"
        reject_link(root / "lean")
        reject_link(community)
        if not community.is_dir():
            raise ValueError("Expected lean/Conjectures under each checkout")
        start = root if include_other and root == repo else community
        for directory, children, files in os.walk(start, onerror=fail):
            directory = Path(directory)
            children[:] = sorted(
                name for name in children
                if (not name.startswith(".") or
                    (include_other and root == repo and
                     (directory / name).relative_to(root).as_posix() == PUBLIC_PACKAGES))
                and name not in {"node_modules", "__pycache__"}
                and directory / name not in (out, altcase)
            )
            for name in children:
                reject_link(directory / name)
            for name in sorted(files):
                if name.startswith(".") or not (name.endswith(".lean") or
                        (include_other and name == "lakefile.toml")):
                    continue
                file = directory / name
                reject_link(file)
                rel = file.relative_to(root).as_posix()
                if not file.is_file() or rel in seen:
                    raise ValueError(f"Not a unique regular source: {rel}")
                seen.add(rel)
                yield rel, file.read_bytes()


def verified_index(path, metadata):
    if path is None:
        return None
    raw = path.read_bytes()
    index = json.loads(raw)
    if not isinstance(index, dict) or any(
            not isinstance(value, str) or not re.fullmatch("[0-9a-f]{64}", value)
            for value in index.values()):
        raise ValueError("Expected a JSON object mapping module names to lowercase SHA-256")
    metadata["index_sha256"] = hashlib.sha256(raw).hexdigest()
    return index


IMPORT_LINE = re.compile(
    r"(?m)^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+"
    r"(?:all[ \t]+)?([\w.«»']+)"
)
POWER_LINE = re.compile(
    r"(?m)^\s*(?:public\s+)?theorem\s+(\S+)\s*\(n\s*:\s*ℕ\)\s*:\s*"
    r"(\d+)\s*∣\s*n\s*\^\s*\2\s*-\s*n\s*:="
)


def scan(files, verified, metadata):
    """Read files once and resolve exact module names after collecting the headers."""
    temp, outside, delta, power, packages = {}, [], [], set(), {}
    duplicates = 0
    for path, raw in files:
        if path.endswith("/lakefile.toml") or path == "lakefile.toml":
            cfg = tomllib.loads(raw.decode("utf-8-sig"))
            dirs = {cfg.get("srcDir", "")}
            for key in ("lean_lib", "lean_exe"):
                dirs.update(t["srcDir"] for t in cfg.get(key, ()) if "srcDir" in t)
            packages[path.rpartition("/")[0]] = dirs
            continue
        primary = path.startswith("lean/Conjectures/")
        try:
            text = raw.decode("utf-8-sig")
            if path.endswith("/lakefile.lean") or path == "lakefile.lean":
                dirs = set(re.findall(r'(?m)^\s*srcDir\s*:=\s*"([^"]+)"', text))
                packages[path.rpartition("/")[0]] = dirs | {""}
            imports, rest = header(text)
        except ValueError as err:
            if not primary:
                outside.append((path, (), type(err).__name__))
                continue
            raise ValueError(path) from err
        if not primary:
            outside.append((path, tuple(sorted({sys.intern(s.replace("«","").replace("»",""))
                                                for s in imports})), "ok"))
            continue
        mod = path[5:-5].replace("/", ".")
        if mod in temp or "." in path[5:-5]:
            raise ValueError("ambiguous module " + path)
        comparison = IMPORT_LINE.findall(text)
        if imports != comparison:
            omitted = sorted(set(imports)-set(comparison))
            extra = sorted(set(comparison)-set(imports))
            lines = text.splitlines()
            evidence = [f"{i+1} {lines[i-1].strip()}" for i,line in enumerate(lines)
                        if i and line.strip() in omitted and
                        lines[i-1].strip() in ("import", "public import")]
            examples = [str(i+1) for i,line in enumerate(lines) if
                        any(line.strip().startswith("import "+name) for name in extra)]
            delta.append((mod, len(imports), len(comparison),
                          "|".join(omitted), "|".join(extra),
                          "|".join(evidence), "|".join(examples)))
        if "∣" in text and any(m[1] in (mod, mod.rsplit(".",1)[-1]) for m in POWER_LINE.finditer(text)):
            power.add(mod)
        unique = {sys.intern(s.replace("«", "").replace("»", "")) for s in imports}
        duplicates += len(imports)-len(unique)
        digest = hashlib.sha256(raw).hexdigest()
        status = ("unread" if verified is None else "absent" if mod not in verified else
                  "match" if digest == verified[mod] else "different")
        temp[sys.intern(mod)] = (tuple(sorted(unique)), sys.intern(rest), status, digest)
        if len(temp) % 25000 == 0:
            print("scanned", len(temp), flush=True)
    missing_from_source = sum(m not in temp for m in verified or ())
    del verified
    names = sorted(temp)
    if not names:
        raise ValueError("No .lean files under lean/Conjectures")
    manifest = hashlib.sha256()
    ids = {name: i for i, name in enumerate(names)}
    edges, external, body, status = [], [], [], []
    for mod in names:
        deps, token, trust, digest = temp.pop(mod)
        manifest.update(f"{digest}  lean/{mod.replace('.', '/')}.lean\n".encode("utf-8"))
        edges.append(tuple(ids[s] for s in deps if s in ids))
        external.append(tuple(s for s in deps if s not in ids))
        body.append(token)
        status.append(trust)
    metadata["source_manifest_sha256"] = manifest.hexdigest()
    metadata["extra_case_variants"] = len(names) - len({name.casefold() for name in names})
    print("scan", len(names), len(outside), len(delta), duplicates, Counter(status), flush=True)
    return (names, edges, external, body, status, outside, delta, duplicates,
            missing_from_source, power, packages)


def package_graphs(outside, packages):
    """Local path matches only. No import is guessed across Lake packages."""
    # These two replay projects explicitly select src/ in their build.py.
    # Wu 2008 history is outside that replay, even for duplicated names.
    wu = "lean/Migrated/subfish-zhou/goldbach-lean/research/wu2008"
    linnik = "research/reference-proofs/linnik-69-slab"
    compact = "lean/Migrated/lsernau/grh-lean/grh-compact_show_term"
    packages = dict(packages)
    packages.update({wu:{"src"}, linnik:{"src"}, compact:{""}})
    groups = defaultdict(list)
    for path, refs, status in outside:
        if path.startswith(wu+"/history/"):
            groups["<Wu history>"].append((path, path, refs, status))
            continue
        base = path.rpartition("/")[0]
        while base and base not in packages:
            base = base.rpartition("/")[0]
        if base not in packages:
            groups["<outside Lake>"].append((path, path, refs, status))
            continue
        relative = path[len(base)+1:] if base else path
        for src in sorted(packages[base], key=lambda d: (-len(d),d)):
            if src and ".." not in src.split("/") and relative.startswith(src.rstrip("/")+"/"):
                relative = relative[len(src.rstrip("/"))+1:]
                break
        groups[base or "."].append((path, relative[:-5].replace("/","."), refs, status))
    results, details = [], []
    for group, rows in sorted(groups.items()):
        rows.sort()
        count = Counter(row[1] for row in rows)
        lookup = {s:i for i,(_,s,_,_) in enumerate(rows)
                  if count[s] == 1 and not group.startswith("<")}
        edges = [[lookup[s] for s in refs if s in lookup] for _,_,refs,_ in rows]
        rev = rev_edges(edges)
        direct = list(map(len, rev))
        try:
            order = topo(edges)
        except ValueError:
            cycle = 1
            reverse = [len(reached(rev,i)) for i in range(len(rows))]
            deps = [len(reached(edges,i)) for i in range(len(rows))]
        else:
            cycle = 0
            reverse = propagate(edges, order, range(len(rows)))
            deps = propagate(rev, order[::-1], range(len(rows)))
        assert sum(deps) == sum(reverse)
        results.append((group, len(rows), sum(direct), sum(len(r[2]) for r in rows)-sum(direct),
                        sum(reverse), max(direct), max(reverse), max(deps), cycle,
                        sum(v>1 for v in count.values()),sum(r[3]!="ok" for r in rows)))
        for i,(path, name, refs, status) in enumerate(rows):
            details.append((path, group, name, len(refs), len(edges[i]), direct[i],
                            reverse[i], deps[i], "|".join(s for s in refs if
                            s.startswith("Conjectures.")), status))
    return results, details


def domain_masks(edges, order, domains):
    """Distinct source domains reaching a target, excluding zero-length paths."""
    masks = [0] * len(edges)
    for i in order:
        mask = masks[i] | (1 << domains[i])
        for dep in edges[i]:
            masks[dep] |= mask
    return masks


def domains_table(edges, rev, order, domains, labels):
    backward = domain_masks(edges, order, domains)
    forward = domain_masks(rev, reversed(order), domains)
    edges_n, direct_left, direct_right = Counter(), Counter(), Counter()
    ss, tt = Counter(), Counter()
    direct_cross, indirect_cross = [], []
    for i, row in enumerate(edges):
        dom = domains[i]
        for j in row:
            edges_n[dom, domains[j]] += 1
        for d in {domains[j] for j in row}:
            direct_left[dom, d] += 1
        other = {domains[j] for j in rev[i]}
        for d in other:
            direct_right[d, dom] += 1
        direct_cross.append(len(other - {dom}))
        indirect_cross.append((backward[i] & ~(1 << dom)).bit_count())
        for m, dst, reverse in [(forward[i], ss, False), (backward[i], tt, True)]:
            while m:
                d = (m & -m).bit_length()-1
                dst[(d, dom) if reverse else (dom, d)] += 1
                m &= m-1
    assert ss.keys() == tt.keys()
    rows = [(labels[a], labels[b], edges_n[a,b], direct_left[a,b], direct_right[a,b],
             ss[a,b], tt[a,b]) for a, b in sorted(ss)]
    return direct_cross, indirect_cross, rows


def overlap_rows(names, edges, rev, domains, labels, direct, reverse, no_entry, clean):
    """Potential overlap, not live workload demand. Sources exclude the selected roots."""
    for scope in ("ALL", "Goldbach"):
        if scope != "ALL" and scope not in labels:
            continue
        index = [i for i in range(len(names)) if scope == "ALL" or labels[domains[i]] == scope]
        for order, metric in (("direct", direct), ("reverse", reverse), ("no_entry", no_entry)):
            chosen, direct_set, reverse_set, dependencies = set(), set(), set(), set()
            naive = 0
            for k,i in enumerate(sorted(index, key=metric.__getitem__, reverse=True)[:50], 1):
                chosen.add(i)
                direct_set.update(rev[i])
                reverse_set.update(reached(rev, i))
                dependencies.add(i)
                dependencies.update(reached(edges, i))
                naive += reverse[i]
                yield (scope, order, k, names[i], naive, len(direct_set-chosen),
                       len(reverse_set-chosen), len(dependencies), sum(clean[j] for j in chosen))


def audit(repo, out, altcase=None, verified=None, include_other=False):
    repo = repo.resolve(strict=True)
    altcase = altcase.resolve(strict=True) if altcase is not None else None
    out = out.resolve()
    if altcase == repo:
        raise ValueError("Use a separate directory for --altcase")
    for root in (repo, altcase):
        if root is not None and (out == root / "lean" or out.is_relative_to(root / "lean" / "Conjectures")):
            raise ValueError("Choose an output directory outside the source tree")
    metadata = {"include_other": include_other, "index_sha256": None}
    files = sources(repo, altcase, out, include_other)
    (names, edges, external, body, status, outside, delta, duplicates,
     missing_from_source, power, packages) = scan(files, verified_index(verified, metadata), metadata)
    n = len(edges)
    order = topo(edges)
    rev = rev_edges(edges)
    labels = sorted({name.split(".", 2)[1] for name in names})
    ids = {name: i for i, name in enumerate(labels)}
    domains = [ids[name.split(".", 2)[1]] for name in names]
    direct_cross, reverse_cross, pairs = domains_table(edges, rev, order, domains, labels)
    frequency = Counter(s for row in external for s in row)
    dom_frequency = Counter(s.split(".", 1)[0] for row in external for s in row)
    direct = list(map(len, rev))
    pure = [not token and bool(edges[i] or external[i]) for i, token in enumerate(body)]
    child_imports = [sum(names[j].startswith(names[i]+".") for j in row)
                     for i, row in enumerate(edges)]
    # Structural sensitivity check only. Many entry modules also define useful results.
    entry = [pure[i] or child_imports[i] > 0 for i in range(n)]
    regular = [i for i, value in enumerate(entry) if not value]
    prefix3_n = [len({".".join(names[j].split(".",3)[:3]) for j in row})
                 for row in rev]
    active = [i for i, x in enumerate(pure) if not x]
    direct_body = [sum(not pure[j] for j in row) for row in rev]
    clean, depth = [True] * n, [0] * n
    for i in reversed(order):
        clean[i] = (status[i] == "match" and all(clean[j] for j in edges[i])
                    and all(not s.startswith("Conjectures.") for s in external[i]))
        depth[i] = max((depth[j]+1 for j in edges[i]), default=0)
    print("external", dom_frequency.most_common(20), "domains", len(labels),
          "pure", sum(pure), "depth", max(depth), flush=True)
    reverse = propagate(edges, order, range(n))
    dependencies = propagate(rev, order[::-1], range(n))
    assert sum(reverse) == sum(dependencies)
    reverse_body = propagate(edges, order, active)
    no_pure = propagate(edges, order, active, pure)
    reverse_regular = propagate(edges, order, regular)
    no_entry = propagate(edges, order, regular, entry)
    via_entry = [x-y for x, y in zip(reverse_regular, no_entry)]
    via_pure = [x-y for x, y in zip(reverse_body, no_pure)]
    assert all(0 <= direct_body[i] <= no_pure[i] <= reverse_body[i] <= reverse[i]
               and direct[i] <= reverse[i] for i in range(n))
    assert all(0 <= no_entry[i] <= no_pure[i] and no_entry[i] <= reverse_regular[i]
               <= reverse_body[i] for i in range(n))
    print("closures", sum(reverse), max(reverse), max(dependencies), flush=True)
    # Queue traversals independently verify all leading nodes on each metric.
    check_ids = set(range(0, n, max(1, n//100)))
    for metric in [direct, reverse, dependencies, direct_cross, reverse_cross, via_pure,
                   via_entry, child_imports, depth]:
        check_ids.update(sorted(range(n), key=metric.__getitem__, reverse=True)[:30])
    checked = []
    for i in sorted(check_ids):
        direct_reach = reached(rev, i)
        forward_reach = reached(edges, i)
        clean_reach = reached(rev, i, pure)
        assert len(direct_reach) == reverse[i]
        assert sum(not pure[j] for j in direct_reach) == reverse_body[i]
        assert len(clean_reach) == no_pure[i]
        assert sum(not entry[j] for j in direct_reach) == reverse_regular[i]
        assert len(reached(rev, i, entry)) == no_entry[i]
        assert len(forward_reach) == dependencies[i]
        assert len({domains[j] for j in direct_reach} - {domains[i]}) == reverse_cross[i]
        checked.append((names[i], reverse[i], no_pure[i], dependencies[i], reverse_cross[i], no_entry[i]))
    direct_imports = sum(direct)
    summary = {
        "conjectures_files": n,
        "other_lean_files": len(outside),
        "domains": len(labels),
        "internal_edges": direct_imports,
        "other_imports": sum(frequency.values()),
        "external_module_names": len(frequency),
        "unresolved_conjectures_edges": dom_frequency["Conjectures"],
        "duplicates": duplicates,
        "header_vs_regex_differences": len(delta),
        "nonempty_import_only_files": sum(pure),
        "no_header_no_body": sum(not body[i] and not pure[i] for i in range(n)),
        "pure_direct_edges": sum(direct)-sum(direct_body),
        "pure_only_direct_targets": sum(a > 0 and b == 0 for a,b in zip(direct, direct_body)),
        "pure_only_paths_from_body": sum(via_pure),
        "targets_affected_by_pure_transit": sum(v > 0 for v in via_pure),
        "own_child_importers": sum(v > 0 for v in child_imports),
        "own_child_edges": sum(child_imports),
        "power_theorem_candidates": len(power),
        "power_with_own_child": sum(v > 0 and names[i] in power for i,v in enumerate(child_imports)),
        "entry_incl_pure": sum(entry),
        "entry_direct_edges": sum(len(edges[i]) for i in range(n) if entry[i]),
        "reverse_pairs_from_regular": sum(reverse_regular),
        "entry_only_paths_from_regular": sum(via_entry),
        "targets_affected_by_entry_transit": sum(v > 0 for v in via_entry),
        "reverse_pairs": sum(reverse),
        "reverse_pairs_from_body": sum(reverse_body),
        "cross_domain_direct_edges": sum(row[2] for row in pairs if row[0]!=row[1]),
        "cross_domain_direct_targets": sum(v > 0 for v in direct_cross),
        "cross_domain_reverse_targets": sum(v > 0 for v in reverse_cross),
        "distinct_cross_domain_direct_pairs": sum(row[0]!=row[1] and row[2]>0 for row in pairs),
        "distinct_cross_domain_reverse_pairs": sum(row[0]!=row[1] for row in pairs),
        "zero_direct": direct.count(0),
        "zero_internal_imports": edges.count(()),
        "isolated": sum(not edges[i] and not direct[i] for i in range(n)),
        "largest_direct": max(direct),
        "largest_reverse": max(reverse),
        "largest_imports": max(map(len, edges)),
        "largest_dependencies": max(dependencies),
        "longest_path_edges": max(depth),
        "closure_plus_self_over_1024": sum(x >= 1024 for x in dependencies),
        "closure_plus_self_eq_1024": dependencies.count(1023),
        "trust_match": status.count("match"),
        "trust_different": status.count("different"),
        "trust_absent": status.count("absent"),
        "trust_unread": status.count("unread"),
        "trust_only": missing_from_source,
        "trust_closure_all_match": sum(clean),
        "queue_check_count": len(checked),
    }
    out.mkdir(parents=True, exist_ok=True)
    write = partial(write_csv, out)
    if include_other:
        packages_table, other_table = package_graphs(outside, packages)
        summary["other_local_edges"] = sum(x[2] for x in packages_table)
        summary["other_local_reachable_pairs"] = sum(x[4] for x in packages_table)
        summary["other_parse_errors"] = sum(x[-1] for x in packages_table)
        summary["other_using_community"] = sum(bool(x[-2]) for x in other_table)
        write("other", "path package local_name distinct_imports package_imports direct reverse "
              "deps community_imports parse_status", other_table)
        write("packages", "package files local_edges other_imports local_reachable_pairs max_direct "
              "max_reverse max_deps cycle ambiguous_local_names parse_errors", packages_table)
    else:
        del summary["other_lean_files"]
    write("modules", "module direct reverse deps imports pure direct_body reverse_body "
          "no_pure via_pure direct_other_domains reverse_other_domains depth trust "
          "closure_all_match external child_imports power_candidate direct_prefixes "
          "reverse_regular no_entry via_entry", (
          (names[i], direct[i], reverse[i], dependencies[i], len(edges[i]), int(pure[i]),
           direct_body[i], reverse_body[i], no_pure[i], via_pure[i], direct_cross[i],
           reverse_cross[i], depth[i], status[i], int(clean[i]), len(external[i]),
           child_imports[i], int(names[i] in power), prefix3_n[i], reverse_regular[i],
           no_entry[i], via_entry[i])
          for i in range(n)))
    write("domains", "source target edges direct_sources direct_targets "
          "transitive_sources transitive_targets", pairs)
    write("external", "name importing_files", sorted(frequency.items(), key=lambda p:(-p[1],p[0])))
    write("headers", "module parsed regex parser_only regex_only wrapped_lines comment_lines", delta)
    write("checked", "module reverse no_pure deps reverse_other_domains no_entry", checked)
    write("overlap", "roots_scope order k added_module sum_reverse distinct_direct_excl_roots "
          "distinct_reverse_excl_roots dependency_union_incl_roots clean_roots",
          overlap_rows(names, edges, rev, domains, labels, direct, reverse, no_entry, clean))
    write("links", "id target_ids unresolved_community_targets", (
          (i+1, " ".join(str(x+1) for x in edges[i]),
           "|".join(s for s in external[i] if s.startswith("Conjectures.")))
          for i in range(n)))
    write("summary", "metric value", summary.items())
    for name in ("modules", "links"):
        with (out / f"02-{name}.csv").open("rb") as stream:
            metadata[f"{name}_sha256"] = hashlib.file_digest(stream, "sha256").hexdigest()
    manifest = out / "02-inputs.json"
    if manifest.is_symlink():
        raise ValueError("Output file is a symlink: 02-inputs.json")
    manifest.write_text(json.dumps(metadata, sort_keys=True, indent=2) + "\n",
                        encoding="utf-8", newline="\n")
    print("Wrote 02-*.csv and 02-inputs.json. See 02-summary.csv for counts.", flush=True)
    return summary


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--repo", type=Path, default=Path("."),
                     help="clean public repository root containing lean/Conjectures (default: .)")
    cli.add_argument("--altcase", type=Path, help="supplementary root containing omitted case variants")
    cli.add_argument("--verified", type=Path, help="local verified-imports.json to compare against raw source bytes")
    cli.add_argument("--include-other", action="store_true",
                     help="also inventory .lean files outside lean/Conjectures in the public checkout")
    cli.add_argument("--out", type=Path, required=True,
                     help="output directory for 02-*.csv and 02-inputs.json (overwrites matching files)")
    args = cli.parse_args()
    try:
        audit(**vars(args))
    except (OSError, ValueError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
