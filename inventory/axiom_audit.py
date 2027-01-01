# -*- coding: utf-8 -*-
"""
axiom_audit — the per-THEOREM axiom ledger of the Lean corpus.

Why this exists. The preprint (§8) claims that `#print axioms` over the
WHOLE corpus returns "does not depend on any axioms". Until now that was
backed by hand-placed `#print axioms` lines against the theorems in the
sources. The defence is sound in principle — a dirty lemma infects
every theorem that uses it, so a clean print at the top transitively
covers its dependencies — but it is an ARGUMENT, and an unused orphan
theorem would escape it entirely. The claim ceiling of an argument is
lower than that of a measurement.

So this stand measures it instead: it extracts every theorem and lemma
name from every module, generates one `#print axioms` per name, runs the
whole thing through Lean, and fails loudly if a single line says anything
other than "does not depend on any axioms".

It also fails on an ORPHAN module: one that carries theorems but is
neither a build target nor imported by one, so no automation ever sees
it. That is not hypothetical — `QuantumWitness.lean` (the MO2 quantum
pole, load-bearing for PSSL) sat outside `defaultTargets` from its
writing until 2026-07-20 and was checked by nobody.

The corpus total is NOT hard-coded here — it is whatever the run reports
(the last line, "ALL CLEAN: N theorems across M modules"), so this file
never carries a second, drifting copy of the number. For the record, on
2026-07-21 (Lean 4.29.1, clean build) that was 371 theorems across 21
modules, every one on the empty axiom list; `inventory/list_theorems.py`
dumps the full names, and CI re-checks on every push.

Since 2027-01-01 there are TWO readings, and both must be clean. The first is the one above: names taken from the TEXT. An
adversarial review planted theorems it does not see: behind `@[simp]` or a docstring on the same line, with a name that starts
with a non-ASCII letter, a `def` whose type is a proposition, and a whole module that is imported but is not in
`defaultTargets`. So the second reading does not parse anything: it walks Lean's ENVIRONMENT, every constant of every module of
ours that the targets reach. RED on an axiom of our own, and on a theorem (or a `def` of a proposition) that reaches an
axiom. Not red, but listed: what Lean itself generates (`injEq`, which uses propext) and definitions of data (tactic and
printing code). `--self-test` plants those cases and demands that the walk catches them; it runs before every audit.

Run:  python3 inventory/axiom_audit.py
Exit 0 = every theorem in the corpus is on the empty axiom list.
"""
import json
import os
import re
import subprocess
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
_LEAN = os.path.join(os.path.dirname(_HERE), "lean")

# Built by lakefile.toml `defaultTargets`, in dependency order. Read from
# the lakefile rather than duplicated, so this stand cannot drift from the
# build: a module added to the corpus and forgotten here would otherwise
# go unaudited — which is exactly how QuantumWitness stayed invisible
# until 2026-07-20.
def build_targets():
    src = open(os.path.join(_LEAN, "lakefile.toml"), encoding="utf-8").read()
    m = re.search(r"defaultTargets\s*=\s*\[(.*?)\]", src, re.S)
    if not m:
        raise SystemExit("lakefile.toml: no defaultTargets")
    return re.findall(r'"([^"]+)"', m.group(1))


def sources():
    """module name -> file: every .lean of the repository under lean/, subfolders too. What git ignores (proofs the bridges
    write out, folders left by an interrupted run, VR's checkout) is not part of the corpus."""
    try:
        listed = subprocess.run(["git", "ls-files", "-co", "--exclude-standard", "--", "."], cwd=_LEAN, capture_output=True,
                                text=True, check=True).stdout.splitlines()
    except (OSError, subprocess.CalledProcessError):        # an export without git: the top folder, as it always was
        listed = os.listdir(_LEAN)
    return {f[:-5].replace("/", "."): os.path.join(_LEAN, f) for f in listed
            if f.endswith(".lean") and not f.startswith(("_axiom_audit_", "vr/"))}


def reached(targets):
    """Our modules the targets reach through imports, the targets included."""
    files, seen, todo = sources(), set(), list(targets)
    while todo:
        m = todo.pop()
        if m in seen or m not in files:
            continue
        seen.add(m)
        src = open(files[m], encoding="utf-8").read()
        todo += re.findall(r"^(?:public\s+)?import\s+(?:all\s+)?(\S+)", src, re.M)
    return seen


def orphans(targets):
    """Modules present in lean/ but built by nobody — the F2 class of bug."""
    return sorted(set(sources()) - reached(targets))


# The walk. `mods` are the modules to read; an empty list means: the constants of the file itself (the self-test).
WALK = r"""
open Lean Meta in
def auditReach (env : Environment) (c : Name) : StateM (Std.HashMap Name Bool) Bool := do
  -- depth first without recursion: a constant is dirty when it reaches an axiom
  let mut order : Array Name := #[]
  let mut todo : Array Name := #[c]
  let mut seen : Std.HashSet Name := {}
  let uses := fun (d : Name) => match env.find? d with
    | none => #[]
    | some ci => ci.type.getUsedConstants ++ (match ci.value? (allowOpaque := true) with | some v => v.getUsedConstants | none => #[])
        ++ (match ci with | .inductInfo v => v.ctors.toArray | _ => #[])
  while todo.size > 0 do
    let d := todo.back!
    todo := todo.pop
    if seen.contains d || (← get).contains d then continue
    seen := seen.insert d
    order := order.push d
    todo := todo ++ uses d
  -- a reached constant that is known dirty, or an axiom, makes everything that reaches it dirty: repeat until nothing changes
  let mut bad : Std.HashSet Name := {}
  for d in order do
    if let some (.axiomInfo _) := env.find? d then bad := bad.insert d
  let mut more := true
  while more do
    more := false
    for d in order.reverse do
      if !bad.contains d then
        let st ← get
        if (uses d).any (fun e => bad.contains e || st.getD e false) then
          bad := bad.insert d
          more := true
  for d in order do modify (·.insert d (bad.contains d))
  return (← get).getD c false

open Lean Meta in
def auditWalk (mods : List Name) : MetaM Unit := do
  let env ← getEnv
  let mut names : Array (Name × Name) := #[]
  if mods.isEmpty then
    names := env.constants.map₂.foldl (fun a c _ => a.push (`here, c)) #[]
  else
    for i in [0:env.header.moduleNames.size] do
      if mods.contains env.header.moduleNames[i]! then
        for c in env.header.moduleData[i]!.constNames do names := names.push (env.header.moduleNames[i]!, c)
  let mut st : Std.HashMap Name Bool := {}
  let mut thms := 0
  for (m, c) in names do
    let some ci := env.find? c | continue
    if let .axiomInfo _ := ci then IO.println s!"WALK RED axiom-declared {m} {c}"
    let prop ← match ci with
      | .thmInfo _ => pure true
      | .defnInfo _ | .opaqueInfo _ => (try isProp ci.type catch _ => pure false)
      | _ => pure false
    if prop then thms := thms + 1
    let (dirty, st') := (auditReach env c).run st
    st := st'
    if dirty then
      let own := match c with
        | .str _ s => s == "injEq" || s == "eq_def" || s.startsWith "eq_" && (s.drop 3).all Char.isDigit || s.startsWith "match_"
        | _ => false
      if prop && !(own || c.isInternal) then IO.println s!"WALK RED proposition-on-an-axiom {m} {c}"
      else if let .axiomInfo _ := ci then pure ()
      else IO.println s!"WALK NOTE {if prop then "generated" else "data"} {m} {c}"
  IO.println s!"WALK DONE {names.size} constants, {thms} propositions, {mods.length} modules"
"""

PLANT = r"""
/-- documented on one line -/ theorem oneLine (p q : Prop) (h : p ↔ q) : p = q := propext h
@[simp] theorem attrLine (p : Prop) : p ∨ ¬p := Classical.em p
theorem φ_law (p : Prop) : p ∨ ¬p := Classical.em p
def defThm : ∀ p : Prop, p ∨ ¬p := Classical.em
axiom cheat : (1 : Nat) = 2
theorem through : (1 : Nat) = 2 := cheat
theorem twice : (1 : Nat) = 2 := through
theorem unfinished : (1 : Nat) = 3 := sorry
theorem fine (p : Prop) (h : p) : p := h
def fineData : Nat := 3
inductive Two | a (n : Nat) | b
"""
PLANTED = {"oneLine", "attrLine", "φ_law", "defThm", "cheat", "through", "twice", "unfinished"}


def run_lean(name, text):
    path = os.path.join(_LEAN, name)
    open(path, "w", encoding="utf-8").write(text)
    try:
        env = dict(os.environ, LEAN_PATH=os.path.join(_LEAN, ".lake/build/lib/lean"))
        r = subprocess.run(["lean", name], cwd=_LEAN, capture_output=True, text=True, timeout=1800, env=env)
    finally:
        os.remove(path)
    return r.stdout + r.stderr


def walk(mods):
    """The second reading: (red lines, note lines, the closing line or None)."""
    if mods is None:
        text = "import Lean\n" + PLANT + "def plantedNames := 0\n" + WALK + "\n#eval auditWalk []\n"
    else:
        listed = ", ".join("`" + m for m in sorted(mods))
        text = "import Lean\n" + "".join(f"import {m}\n" for m in sorted(mods)) + WALK + f"\n#eval auditWalk [{listed}]\n"
    out = run_lean("_axiom_audit_walk.lean", text).split("\n")
    done = [ln for ln in out if "WALK DONE" in ln]
    return ([ln[ln.index("WALK RED") + 9:] for ln in out if "WALK RED" in ln],
            [ln[ln.index("WALK NOTE") + 10:] for ln in out if "WALK NOTE" in ln], done[0] if done else None, out)


def self_test():
    red, _, done, out = walk(None)
    caught = {ln.split()[-1] for ln in red}
    if done is None or caught != PLANTED:
        print("\n  RED: the walk does not catch what was planted: missed", sorted(PLANTED - caught), "extra", sorted(caught - PLANTED))
        print("\n".join("    " + ln for ln in out[:12]))
        return False
    print(f"\n  self-test: {len(PLANTED)} planted theorems and axioms caught, the clean ones left alone")
    return True


CLEAN = "does not depend on any axioms"

_DECL = re.compile(r"^(?:private\s+|protected\s+)?(?:theorem|lemma)\s+"
                   r"([A-Za-z_][\w'.!?]*)")
_NS = re.compile(r"^namespace\s+([A-Za-z_][\w.]*)")
_END = re.compile(r"^end\s+([A-Za-z_][\w.]*)")


def theorem_names(module):
    """Fully qualified theorem names of a module, in source order."""
    src = open(os.path.join(_LEAN, module.replace(".", os.sep) + ".lean"), encoding="utf-8").read()
    stack, names = [], []
    depth = 0                      # глубина блочного комментария /- ... -/
    for line in src.split("\n"):
        s = line.strip()
        # КОММЕНТАРИИ НЕ ЕСТЬ ОБЪЯВЛЕНИЯ. Прежде прибор смотрел на strip'нутую
        # строку и ловил ЛЮБУЮ прозу, начинающуюся словом theorem/lemma: строка
        # «lemma is needed — see the header» в шапке модуля дала имя `...is`,
        # а с ним ложный КРАСНЫЙ и завышенный счёт. Найдено 2026-09-05.
        открыто, закрыто = s.count("/-"), s.count("-/")
        внутри = depth > 0
        depth = max(0, depth + открыто - закрыто)
        if внутри or открыто or s.startswith("--"):
            continue
        m = _NS.match(s)
        if m:
            stack.append(m.group(1))
            continue
        m = _END.match(s)
        if m and stack and m.group(1) == stack[-1]:
            stack.pop()
            continue
        m = _DECL.match(s)
        if m:
            names.append(".".join(stack + [m.group(1)]))
    return names


def audit(modules, imports):
    """Generate one #print axioms per theorem, run Lean, return the lines."""
    names = {m: theorem_names(m) for m in modules}
    body = [f"import {m}" for m in imports] + [""]
    for m in modules:
        body += [f"-- {m} ({len(names[m])})"] + \
                [f"#print axioms {n}" for n in names[m]]
    path = os.path.join(_LEAN, "_axiom_audit_scratch.lean")
    open(path, "w", encoding="utf-8").write("\n".join(body) + "\n")
    try:
        env = dict(os.environ, LEAN_PATH=os.path.join(_LEAN,
                                                      ".lake/build/lib/lean"))
        r = subprocess.run(["lean", "_axiom_audit_scratch.lean"], cwd=_LEAN,
                           capture_output=True, text=True, timeout=1800,
                           env=env)
    finally:
        os.remove(path)
    out = [ln for ln in (r.stdout + r.stderr).split("\n") if ln.strip()]
    return names, out


def report(label, names, out):
    total = sum(len(v) for v in names.values())
    dirty = [ln for ln in out if CLEAN not in ln]
    print(f"\n  {label}: {total} theorems in {len(names)} modules")
    for m, v in names.items():
        print(f"    {m:18s} {len(v):3d}")
    print(f"    axiom-print lines returned : {len(out)}")
    print(f"    on the EMPTY axiom list    : {len(out) - len(dirty)}")
    if dirty:
        print(f"    NOT CLEAN ({len(dirty)}):")
        for ln in dirty:
            print(f"      {ln}")
    return dirty, total, len(out)


if __name__ == "__main__":
    print("=" * 72)
    print("AXIOM AUDIT — every theorem of the corpus, not a sample")
    print("=" * 72)

    if not os.path.isdir(os.path.join(_LEAN, ".lake/build/lib/lean")):
        print("\n  no build artifacts; run `lake build` in lean/ first")
        sys.exit(1)

    targets = build_targets()
    # An orphan carrying theorems is the F2 bug: content checked by no
    # automation. An orphan with none is a generator script (BridgeGen
    # feeds bridge.py by #eval) — nothing to audit, so it is only noted.
    stray = [(m, len(theorem_names(m))) for m in orphans(targets)]
    unchecked = [m for m, n in stray if n]
    for m, n in stray:
        if not n:
            print(f"\n  note: {m}.lean is built by nobody, but carries no "
                  "theorems (generator script) — nothing to audit")
    if unchecked:
        print(f"\n  RED: {len(unchecked)} module(s) with theorems built by "
              "nobody — not a target, not imported by one:")
        for m in unchecked:
            print(f"    {m}.lean  ({dict(stray)[m]} theorems)")
        print("  Their theorems are checked by no automation. Add them to "
              "defaultTargets in lean/lakefile.toml.")
        sys.exit(1)

    if not self_test():
        sys.exit(1)
    mods = reached(targets)
    extra = sorted(mods - set(targets))
    if extra:
        print("  note: imported by a target but not listed in defaultTargets:", ", ".join(extra))
    red, notes, done, out = walk(mods)
    if done is None:
        print("\n  RED: the walk of the environment did not finish:")
        print("\n".join("    " + ln for ln in out[:12]))
        sys.exit(1)
    data = [n for n in notes if n.startswith("data")]
    print("  environment walk:", done[done.index("WALK DONE") + 10:])
    print(f"    reach an axiom, not propositions of ours: {len(notes) - len(data)} generated by Lean, {len(data)} definitions of data")
    if "--notes" in sys.argv:
        print("\n".join("      " + n for n in notes))
    if red:
        print(f"\n  RED: {len(red)} in the environment:")
        print("\n".join("    " + ln for ln in red))
        sys.exit(1)

    order = list(targets) + extra
    n1, o1 = audit(order, order)
    d1, t1, c1 = report("build targets", n1, o1)

    print("\n" + "=" * 72)
    bad, missed = d1, t1 - c1
    t2 = 0
    if bad:
        print(f"RED: {len(bad)} theorem(s) carry axioms")
        sys.exit(1)
    if missed:
        print(f"RED: {missed} theorem(s) produced no axiom line "
              "(name extraction out of step with the sources)")
        sys.exit(1)
    print(f"ALL CLEAN: {t1} theorems across {len(order)} modules, "
          "every one on the empty axiom list.")
