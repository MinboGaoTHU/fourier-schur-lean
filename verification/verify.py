"""Offline release checks, standalone Comparator batch extraction and axiom diff."""
import argparse
import csv
import hashlib
import json
import os
import re
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
V = Path("verification")
R = V / "recorded"
MAIN = "FourierSchur.Paper.theorem_1_1"
AXIOMS = ["propext", "Quot.sound", "Classical.choice"]


def check(test, message):
    if not test:
        raise SystemExit(f"FAIL {message}")


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def data(path):
    return json.loads(path.read_bytes())


def rows(path):
    with path.open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def manifest():
    files = set()
    for line in Path("MANIFEST.sha256").read_text().splitlines():
        digest, name = line.split("  ", 1)
        p = Path(name)
        check(not p.is_absolute() and ".." not in p.parts and name not in files, name)
        check(p.is_file() and not p.is_symlink() and sha(p) == digest, name)
        files.add(name)
    sources = set()
    for folder in ("FourierSchur", "Reference", "Vendor", "verification", "tools"):
        sources.update(str(p) for p in Path(folder).rglob("*.lean") if ".lake" not in p.parts)
    sources.update(str(p) for p in Path().glob("*.lean"))
    check(sources == {n for n in files if n.endswith(".lean")}, "unexpected Lean files")
    print(f"PASS {len(files):,} release files, including {len(sources):,} Lean files")


def check_sources(report, targets):
    path = V / "build-sources.json"
    check(sha(path) == data(V / "index.json")["sources"], "base source manifest")
    recorded = data(path)
    check(len(recorded) == report["modules"] == 1070, "base source count")
    graph = {}
    imports = re.compile(r"^import\s+([\w.]+)", re.M)
    decl = re.compile(r"^(?:@\[.*?\] )?(?:theorem|lemma)\s+([^ :\n]+)")
    forbidden = re.compile(r"\b(?:sorry|sorryAx|admit|axiom|native_decide)\b")
    locations = {}
    for name in [*recorded, "QFT.lean", "QFTChallenge.lean"]:
        p = Path(name)
        if name in recorded:
            check(sha(p) == recorded[name], f"base source {name}")
        s = p.read_text(encoding="utf-8")
        module = ".".join(p.with_suffix("").parts)
        graph[module] = [x for x in imports.findall(s)
                         if x.split(".")[0] not in ("Mathlib", "Init", "Lean", "Std")]
        if name.startswith(("Reference/", "Challenge.", "QFTChallenge.")):
            continue
        if forbidden.search(s):
            code = re.sub(r"/-.*?-/|--[^\n]*", "", s, flags=re.S)
            check(not forbidden.search(code), f"proof source scan {name}")
        if name.startswith("FourierSchur/"):
            for i, line in enumerate(s.splitlines(), 1):
                match = decl.match(line)
                if match:
                    locations[p.relative_to("FourierSchur").with_suffix("").as_posix(), i] = match[1]

    def closure(root):
        pending = [root]
        seen = set()
        while pending:
            m = pending.pop()
            check(m in graph, f"missing local module {m}")
            if m not in seen:
                seen.add(m)
                pending.extend(graph[m])
        return seen

    for root, prefix, wrapper in [("Solution", "FourierSchur.", "QFT"),
                                  ("Challenge", "Reference.", "QFTChallenge")]:
        expected = {n for n in graph if n.startswith((prefix, "Vendor."))} | {root}
        check(closure(root) == expected and len(expected) == 539, f"{root} import closure")
        check(closure(wrapper) - {wrapper} <= expected, f"{wrapper} import closure")
    check(len({a["module"] for a in targets}) == 530, "proof groups")
    for m in {t["module"] for t in targets}:
        suffix = m.replace("/", ".")
        lhs = graph["FourierSchur." + suffix]
        rhs = graph["Reference." + suffix]
        check([k.replace("FourierSchur.", "Reference.") for k in lhs] == rhs, f"paired imports {m}")
    for t in targets:
        key = (t["module"], int(t["line"]))
        check(key in locations and t["name"].endswith("." + locations.pop(key)), t["name"])
    check(not locations, "missing base declaration locations")
    proof = Path("QFT.lean").read_text(encoding="utf-8")
    challenge = Path("QFTChallenge.lean").read_text(encoding="utf-8")
    prefix = proof.split(" := by\n", 1)[0].replace("import FourierSchur.", "import Reference.", 1)
    check(challenge == prefix + " := by sorry\n\nend FourierSchur.Paper\n", "QFT statement")
    print("PASS 1,070 base inputs, separate proof/reference roots, matching QFT statement")


def batches(targets, report):
    primary = defaultdict(list)
    extra = defaultdict(list)
    for t in targets:
        name, owner = t["name"], int(t["batch"])
        primary[owner].append(name)
        if t["also_checked_in"] != "-":
            for n in t["also_checked_in"].split(","):
                extra[int(n)].append(name)
    ids = set(range(1, 12))
    check(set(primary) == ids and set(extra) <= ids, "batch numbers")
    result = {}
    ordered = data(V / "index.json")["ordered_names_sha256"]
    for row in report["cli"]:
        i = row["batch"]
        names = primary[i] + sorted(extra[i])
        digest = hashlib.sha256(("\n".join(names) + "\n").encode()).hexdigest()
        check(digest == ordered[i - 1], f"batch {i} name digest")
        check(row["checked"] == len(names) == len(set(names)), f"batch {i} count")
        check(row["primary"] == len(primary[i]), f"batch {i} primary count")
        result[i] = names
    check(set(result) == ids and sum(map(len, result.values())) == report["cli_checks"] == 50569,
          "standalone Comparator coverage")
    return result


def indices(targets, report, config):
    names = set(config["theorem_names"])
    check(len(names) == len(config["theorem_names"]) == len(targets) == report["targets"] == 45614,
          "base target count")
    check({t["name"] for t in targets} == names, "base target names")
    check(AXIOMS == report["allowed_axioms"] == config["permitted_axioms"], "permitted axioms")
    masks = [t["axioms"] for t in targets]
    check(all(re.fullmatch("[01]{3}", m) for m in masks), "invalid axiom mask")
    check([sum(m[i] == "1" for m in masks) for i in range(3)] == report["axiom_counts"],
          "axiom totals")
    for label, count in [("obstructions", 457), ("endpoints", 27898), ("paper", 12)]:
        cfg = data(V / f"{label}.json")
        listed = set(cfg["theorem_names"])
        check(AXIOMS == cfg["permitted_axioms"] and len(listed) == len(cfg["theorem_names"]) == count,
              f"{label} config")
        check(listed - names == ({MAIN} if label == "paper" else set()), f"{label} target set")
    paper = rows(V / "paper.tsv")
    kinds = Counter(p["kind"] for p in paper)
    check(kinds == dict(Algorithm=10, Definition=3, Corollary=1, Lemma=62, Proposition=3, Theorem=3)
          and len({p["id"] for p in paper}) == 82, "numbered items")
    for p in paper:
        links = [p["entry"]] + p["related"].split()
        check(set(links) <= names | {MAIN} and 1 <= int(p["page"]) <= 50, p["id"])
    print("PASS 82 paper items, 45,614 base targets, 11 batches and one additional theorem")
    print(f"PASS axiom masks {report['axiom_counts']} in order {AXIOMS}, {masks.count('000')} empty")


def records(report):
    base = (R / "BaseCLI.log").read_text()
    paper = (R / "Paper.log").read_text()
    accepted = "Lean default kernel accepts the solution\nYour solution is okay!"
    check(base.count(accepted) == len(report["cli"]) and paper.count(accepted) == 1,
          "recorded kernel outcomes")
    for row in report["cli"]:
        line = f'Batch {row["batch"]}  {row["primary"]} primary  {row["checked"]} checked'
        check(line in base, f"recorded CLI count {row['batch']}")
    for p in (Path("QFT.lean"), Path("QFTChallenge.lean"), V / "paper.json", V / "cli.sh"):
        check(sha(p) == data(V / "index.json")["paper_inputs"][str(p)], f"paper input {p}")
    check(all(paper.count(n + ",") >= 2 for n in data(V / "paper.json")["theorem_names"]),
          "paper export targets")
    print("PASS historical kernel log excerpts and current paper input digests")


def documentation(targets):
    locations = {t["name"]: f'../FourierSchur/{t["module"]}.lean#L{t["line"]}' for t in targets}
    locations[MAIN] = "../QFT.lean#L17"
    indices = [Path("docs", n).read_text(encoding="utf-8")
               for n in ("correspondence.md", "correspondence.zh.md")]
    proofs = Path("docs/proofs.md").read_text(encoding="utf-8")
    for item in rows(V / "paper.tsv"):
        anchor = item["id"].lower().replace(".", "-")
        for index in indices:
            lines = [s for s in index.splitlines() if f"(proofs.md#{anchor})" in s]
            check(len(lines) == 1 and f'(QFT.pdf#page={item["page"]})' in lines[0]
                  and f'({locations[item["entry"]]})' in lines[0], f'index {item["id"]}')
        block = proofs.split(f'<a id="{anchor}"></a>', 1)[-1].split('<a id="', 1)[0]
        for name in [item["entry"]] + item["related"].split():
            check(f"({locations[name]})" in block, f"paper proof link {name}")
    counts = {}
    checked = 0
    for md in [*Path().glob("*.md"), *Path("docs").glob("*.md"),
               Path("Vendor/README.md"), Path("tools/PROVENANCE.md")]:
        for link in re.findall(r"\]\(([^)\n]+)\)", md.read_text(encoding="utf-8")):
            if link.startswith(("https://", "http://")):
                continue
            file, _, tag = link.partition("#")
            p = (md.parent / file).resolve()
            check(ROOT in p.parents and p.exists(), f"{md} link {link}")
            if tag and p.suffix == ".lean":
                if p not in counts:
                    counts[p] = len(p.read_text(encoding="utf-8").splitlines())
                m = re.fullmatch(r"L(\d+)(?:-L(\d+))?", tag)
                check(m and 1 <= int(m[1]) <= int(m[2] or m[1]) <= counts[p], f"{md} line {link}")
            elif tag and p.suffix == ".md":
                check(f'id="{tag}"' in p.read_text(encoding="utf-8"), f"{md} anchor {link}")
            elif tag and p.suffix == ".pdf":
                check(re.fullmatch(r"page=\d+", tag) and 1 <= int(tag[5:]) <= 50, link)
            checked += 1
    print(f"PASS {checked:,} local documentation links and both paper indices")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="mode")
    commands.add_parser("batch").add_argument("number", type=int, choices=range(1, 12))
    commands.add_parser("axioms")
    args = parser.parse_args()
    report = data(R / "results.json")
    targets = rows(V / "targets.tsv")
    check(sha(V / "comparator.json") == data(V / "index.json")["base_config"], "Comparator config")
    config = data(V / "comparator.json")
    if args.mode == "batch":
        config["theorem_names"] = batches(targets, report)[args.number]
        dest = Path(f".lake/qft/part-{args.number:03d}.json")
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(json.dumps(config, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        print(dest)
    elif args.mode == "axioms":
        actual = rows(Path("per-target.tsv"))
        check([a["theorem"] for a in actual] == config["theorem_names"], "report order")
        masks = {t["name"]: t["axioms"] for t in targets}
        for a in actual:
            check("".join(a[k] for k in AXIOMS) == masks[a["theorem"]], a["theorem"])
        print(f"PASS {len(actual):,} axiom reports match the recorded masks")
    else:
        manifest()
        check(Path("lean-toolchain").read_text().strip() == report["toolchain"], "toolchain")
        batches(targets, report)
        indices(targets, report, config)
        check_sources(report, targets)
        documentation(targets)
        records(report)


if __name__ == "__main__":
    main()
