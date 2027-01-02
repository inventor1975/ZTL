# -*- coding: utf-8 -*-
"""blueprint_links — every "Lean" button of the blueprint leads to a theorem that exists.

Why this exists (MEASURED 2027-01-02). The blueprint named 242 Lean declarations; 38 of them had been removed from the
corpus on 2026-11-22 and nobody noticed for six weeks, because `leanblueprint web` does not look. And all 242 buttons
led to `/docs/find/#doc/…`, a documentation site this repository never built: every click ended in a 404.

    python3 inventory/blueprint_links.py --ask            # with Lean: ask the built corpus, write blueprint/lean_links.json
    python3 inventory/blueprint_links.py --check          # without Lean: the names, the JSON and the sources agree
    python3 inventory/blueprint_links.py --html WEB SHA   # rewrite the buttons of the built pages: the line in the source
                                                          # at commit SHA, and the Agda twin when there is one
    ... --root DIR                                       # the same for a blueprint of another repository whose Lean
                                                          # proofs live here (QZ): DIR/blueprint; the links go to the
                                                          # commit of this repository that --ask wrote down
    ... --root DIR --own                                  # DIR has its own Lean (VR): its modules, its axiom lists

`--ask` is red when a name is not in Lean's environment, or when it reaches an axiom: the blueprint says "empty axiom
list" of everything it marks. `--check` runs before every publication, so a stale name cannot be published.
"""
import json
import os
import re
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = os.path.join(ROOT, "lean")
HOME = os.path.abspath(sys.argv[sys.argv.index("--root") + 1]) if "--root" in sys.argv else ROOT
OWN = "--own" in sys.argv                       # the Lean sources are in HOME itself, modules in folders, axioms listed and not forbidden
if OWN:
    LEAN = HOME
TEX = os.path.join(HOME, "blueprint", "src", "content.tex")
OUT = os.path.join(HOME, "blueprint", "lean_links.json")
QZ = os.environ.get("QZ_PUBLIC", os.path.join(os.path.dirname(ROOT), "QZ-public"))
REPO, AGDA = "https://github.com/inventor1975/" + ("VRCycle" if OWN else "ZTL"), "https://github.com/inventor1975/QZ"
KINDS = r"(?:theorem|lemma|def|structure|inductive|abbrev|class|instance)"


def names(tex):
    """the declarations the blueprint leans on, in order, without repeats"""
    body = re.sub(r"(?<!\\)%.*", "", tex)
    return list(dict.fromkeys(x.strip() for m in re.findall(r"\\lean\{([^}]*)\}", body) for x in m.split(",") if x.strip()))


def text():
    """the whole text: content.tex and the chapters it takes in"""
    body = open(TEX, encoding="utf-8").read()
    return re.sub(r"\\input\{([^}]*)\}", lambda m: open(os.path.join(os.path.dirname(TEX), m[1] + ("" if m[1].endswith(".tex") else ".tex")), encoding="utf-8").read(), body)


def line_of(src, name):
    """the line where `name` is declared, reading `namespace` and `end`; None when it is not there"""
    space, hit = [], None
    for i, l in enumerate(src.splitlines(), 1):
        if m := re.match(r"namespace\s+(\S+)", l):
            space.append(m[1])
        elif (m := re.match(r"end\s+(\S+)", l)) and space and space[-1] == m[1]:
            space.pop()
        elif m := re.match(rf"\s*(?:@\[[^\]]*\]\s*)?(?:/--.*?-/\s*)?(?:(?:private|protected|noncomputable|partial)\s+)*{KINDS}\s+([^\s:({{\[]+)", l):
            full = m[1][7:] if m[1].startswith("_root_.") else ".".join(space + [m[1]])
            if full == name:
                hit = hit or i
    return hit


def source(module):
    return os.path.join(LEAN, *module.split(".")) + ".lean"


def ask(want):
    """(found, problems): Lean's own answer about every name"""
    built = os.path.join(LEAN, ".lake", "build", "lib", "lean")
    if OWN:
        return answer(want, "import VR\nimport VRClassical\n", ["lake", "env", "lean"], None)
    have = {f[:-5]: set(re.findall(r"^import\s+(\S+)", open(os.path.join(LEAN, f), encoding="utf-8").read(), re.M))
            for f in os.listdir(LEAN) if f.endswith(".lean")}
    gone = {m for m in have if not os.path.exists(os.path.join(built, m + ".olean"))}
    while more := {m for m, i in have.items() if i & gone} - gone:
        gone |= more
    targets = re.findall(r'"([^"]+)"', re.search(r"defaultTargets\s*=\s*\[(.*?)\]", open(os.path.join(LEAN, "lakefile.toml")).read(), re.S)[1])
    if gone & set(targets):
        print("  not built, so not asked:", ", ".join(sorted(gone & set(targets))))
    return answer(want, "\n".join(f"import {m}" for m in targets if m in have and m not in gone), ["lean"], built)


def answer(want, imports, lean, built):
    prog = imports + """
import Lean
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for w in [""" + ", ".join(f'"{n}"' for n in want) + """] do
    let n := w.toName
    if !env.contains n then IO.println s!"GONE\\t{w}" else
      let ax ← liftCoreM (collectAxioms n)
      let m := (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i.toNat]!)
      IO.println s!"HAVE\\t{w}\\t{m.getD `none}\\t{ax.toList}"
  IO.println "ASKED"
"""
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as f:
        f.write(prog)
    try:
        r = subprocess.run([*lean, f.name], cwd=LEAN, capture_output=True, text=True, env=dict(os.environ, **({"LEAN_PATH": built} if built else {})))
    finally:
        os.remove(f.name)
    if "ASKED" not in r.stdout:
        return {}, ["Lean did not answer: " + (r.stdout + r.stderr)[-600:]]
    found, bad = {}, []
    for l in r.stdout.splitlines():
        p = l.split("\t")
        if p[0] == "GONE":
            bad.append(f"no such declaration: {p[1]}")
        elif p[0] == "HAVE":
            found[p[1]] = {"module": p[2]}
            if p[3] != "[]":
                if OWN:
                    found[p[1]]["axioms"] = p[3].strip("[]").split(", ")
                else:
                    bad.append(f"{p[1]} reaches {p[3]}")
    return found, bad


def twins(found):
    """the Agda twin of each name, from Crosswalk.tsv of the public QZ at its published commit"""
    table = os.path.join(QZ, "Crosswalk.tsv")
    if not os.path.exists(table):
        print("  no public QZ beside this repository: the Agda links stay as they are")
        return None
    sha = subprocess.run(["git", "-C", QZ, "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    rows = [l.split("\t") for l in open(table, encoding="utf-8").read().splitlines()[1:]]
    where = {r[0]: r[1] for r in rows if len(r) > 2 and r[2].startswith("ported")}
    for n, d in found.items():
        full = where.get(f"{d['module'].replace('.', '/')}.lean:{n}")
        if not full:
            continue
        parts = full.split(".")
        for k in range(len(parts) - 1, 0, -1):
            path = "/".join(parts[:k]) + ".agda"
            if os.path.exists(os.path.join(QZ, path)):
                src = open(os.path.join(QZ, path), encoding="utf-8").read().splitlines()
                at = next((i for i, l in enumerate(src, 1) if re.match(rf"\s*(?:data |record )?{re.escape(parts[-1])}(\s|$)", l)), None)
                d["agda"] = {"name": full, "path": path, **({"line": at} if at else {})}
                break
    return sha


def check(tex, links):
    """what is wrong without asking Lean: a name not in the JSON, a JSON row for nothing, a declaration not in its source"""
    want, have, bad = names(tex), links.get("names", {}), []
    bad += [f"{n}: not in lean_links.json (run --ask)" for n in want if n not in have]
    bad += [f"{n}: in lean_links.json, not in the blueprint" for n in have if n not in want]
    for n in want:
        if n in have:
            p = source(have[n]["module"])
            if not os.path.exists(p) or line_of(open(p, encoding="utf-8").read(), n) is None:
                bad.append(f"{n}: not declared in {have[n]['module']}.lean any more")
    # MEASURED 2027-01-02: VR's links were published with a commit of ZTL in them, and every one was a 404
    if "lean_commit" in links and (OWN or HOME == ROOT):
        bad.append("lean_commit belongs only where the proofs live in another repository")
    labels = re.findall(r"\\label\{([^}]*)\}", tex)
    bad += [f"label {x} twice" for x in sorted({x for x in labels if labels.count(x) > 1})]
    bad += [f"\\uses or \\ref of an unknown label: {x.strip()}" for m in re.findall(r"\\(?:uses|ref)\{([^}]*)\}", tex) for x in m.split(",") if x.strip() not in labels]
    return bad


def html(web, sha, links):
    """the buttons lead to the source at `sha`; a twin gets its own link"""
    n_lean = n_agda = 0
    left = set()
    def lean(m):
        nonlocal n_lean
        name = m[1]
        d = links["names"].get(name)
        if d is None:
            left.add(name)
            return m[0]
        at = line_of(open(source(d["module"]), encoding="utf-8").read(), name)
        n_lean += 1
        return f'href="{REPO}/blob/{sha}/{"" if OWN else "lean/"}{d["module"].replace(".", "/")}.lean#L{at}"'
    def agda(m):
        nonlocal n_agda
        d = links["names"].get(m[2], {})
        t, price = d.get("agda"), f' <small>({"rests on " + ", ".join(d["axioms"]) if "axioms" in d else "no axioms"})</small>' if OWN and d else ""
        if not t:
            return m[0] + price
        n_agda += 1
        url = f'{AGDA}/blob/{links["agda_commit"]}/{t["path"]}' + (f'#L{t["line"]}' if "line" in t else "")
        return f'{m[0]} <a href="{url}" class="lean_decl" title="{t["name"]}">(Agda)</a>{price}'
    for d, _, fs in os.walk(web):
        for f in fs:
            if f.endswith(".html"):
                p = os.path.join(d, f)
                s = open(p, encoding="utf-8").read()
                t = re.sub(r'(<a href="[^"]*/find/#doc/[^"]*" class="lean_decl">([^<]+)</a>)', agda, s)
                t = re.sub(r'href="[^"]*/find/#doc/([^"]+)"', lean, t)
                t = t.replace('<button class="modal lean">L∃∀N</button>', '<button class="modal lean" title="open the proof in the source">Proof</button>')
                t = t.replace("<h1>Lean declarations</h1>", "<h1>The proof, in the source</h1>")
                if t != s:
                    open(p, "w", encoding="utf-8").write(t)
    print(f"  {n_lean} Lean links, {n_agda} Agda links")
    return [f"a button without a place: {x}" for x in sorted(left)] + ([] if n_lean else ["no button found in the pages"])


def self_test(tex, links):
    first = names(tex)[0]
    renamed = check(tex.replace("{" + first, "{" + first + "_old", 1), links)
    moved = json.loads(json.dumps(links))
    moved["names"][first]["module"] = "ZNone"
    return bool(renamed) and bool(check(tex, moved)) and bool(check(tex + "\\uses{thm:nowhere}", links)) and line_of("namespace A\ntheorem b : X\nend A\ntheorem c : X", "A.c") is None


def main():
    tex = text()
    if "--ask" in sys.argv:
        found, bad = ask(names(tex))
        if not bad:
            sha = twins(found)
            old = json.load(open(OUT, encoding="utf-8")) if os.path.exists(OUT) else {}
            if sha is None:
                for n, d in found.items():
                    if "agda" in old.get("names", {}).get(n, {}):
                        d["agda"] = old["names"][n]["agda"]
                sha = old.get("agda_commit")
            here = subprocess.run(["git", "-C", ROOT, "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
            json.dump({"_": "written by inventory/blueprint_links.py --ask; do not edit", **({"lean_commit": here} if HOME != ROOT and not OWN else {}), "agda_commit": sha, "names": dict(sorted(found.items()))},
                      open(OUT, "w", encoding="utf-8"), ensure_ascii=False, indent=1)
            plain = sum("axioms" not in d for d in found.values())
            print(f"  {len(found)} declarations, all in Lean's environment; {plain} on the empty axiom list; {sum('agda' in d for d in found.values())} with an Agda twin")
    else:
        links = json.load(open(OUT, encoding="utf-8"))
        bad = check(tex, links)
        if not bad and not self_test(tex, links):
            bad = ["the check does not notice planted mistakes"]
        if not bad and "--html" in sys.argv:
            i = sys.argv.index("--html")
            bad = html(sys.argv[i + 1], links.get("lean_commit") or sys.argv[i + 2], links)
    print("\n".join("  RED " + b for b in bad) if bad else "BLUEPRINT GREEN: every name is a declaration that is there")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
