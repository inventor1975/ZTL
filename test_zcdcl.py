# -*- coding: utf-8 -*-
"""OUR SAT SOLVER AND ITS CERTIFICATES (zcdcl, zlrat; 2026-11-30, the curator: «свой… не хочется сторонне зависеть»).

  1. zcdcl against brute force on random CNF: every "SAT" model satisfies the formula, every "UNSAT" carries an LRAT
     certificate that zlrat (the Python twin of lean/ZLrat.lean's check) accepts, and the answer is brute force's
  2. van der Waerden W(3,3) = 9, W(3,4) = 18, W(3,5) = 22: SAT below, UNSAT at the number, certificates accepted
  3. the Lean kernel accepts our solver's certificates for W(3,3) and W(3,4) (lrat/lrat2lean.py -> `lake env lean`):
     the chain ends in a theorem on the empty axiom list, not in this file's word
  4. the judge's CLASSICALLY TRUE past zreach's form: `_stable_by_search` equals the exact enumeration on random claims; "xor
     of 14 <-> xor of 14" is UNEARNED, CLASSICALLY TRUE, its mirror UNEARNED, CLASSICALLY FALSE (both were UNSEARCHED); xor of 40 stays
     UNSEARCHED (parity is hard for resolution — a searcher's limit, said, never a verdict)
MEASURED before this test: 3,000 random CNF vs brute force, 0 wrong; 991,763 random claims, search == exact.
"""
import itertools
import os
import random
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import zcdcl       # noqa: E402
import zlrat       # noqa: E402
import ztljudge    # noqa: E402
from ztljudge import formalize, _full, _kernel, _atoms   # noqa: E402
from zread import stable as zread_stable                  # noqa: E402

FAILS = []


def check(ok, what):
    print(("  ok   " if ok else "  FAIL ") + what)
    if not ok:
        FAILS.append(what)


def sat_by(model, cnf):
    return all(any((model.get(abs(x), False) if x > 0 else not model.get(abs(x), False)) for x in c) for c in cnf)


def brute(cnf, n):
    for bits in itertools.product([False, True], repeat=n):
        if sat_by({i + 1: b for i, b in enumerate(bits)}, cnf):
            return True
    return False


print("### 1. zcdcl against brute force")
rg = random.Random(1)
wrong = n_sat = n_unsat = 0
for _ in range(1500):
    n = rg.randint(3, 11)
    cnf = zcdcl.normalize([[rg.choice([-1, 1]) * rg.randint(1, n) for _ in range(rg.randint(1, 4))]
                           for _ in range(int(n * rg.uniform(2, 6)))])
    res, truth = zcdcl.solve(cnf), brute(cnf, n)
    if res[0] == "SAT":
        ok = truth and sat_by(res[1], cnf)
        n_sat += ok
    else:
        ok = (not truth) and zlrat.check_formula(cnf, res[1])
        n_unsat += ok
    wrong += not ok
check(wrong == 0, f"1500 random CNF: {n_sat} SAT with a model, {n_unsat} UNSAT with an accepted certificate, {wrong} wrong")


def vdw_cnf(N, k):
    out = subprocess.run([sys.executable, os.path.join(HERE, "lrat", "vdw.py"), str(N), str(k)],
                         capture_output=True, text=True, check=True).stdout
    return [[int(x) for x in l.split()[:-1]] for l in out.splitlines() if l.strip() and not l.startswith(("p", "c"))]


print("### 2. van der Waerden")
certs = {}
for N, k, want in ((8, 3, "SAT"), (9, 3, "UNSAT"), (17, 4, "SAT"), (18, 4, "UNSAT"), (21, 5, "SAT"), (22, 5, "UNSAT")):
    cnf = vdw_cnf(N, k)
    r = zcdcl.solve(cnf)
    ok = r[0] == want and (sat_by(r[1], cnf) if want == "SAT" else zlrat.check_formula(cnf, r[1]))
    if want == "UNSAT":
        certs[(N, k)] = r[1]
    check(ok, f"W(3,{k}) at N = {N}: {r[0]}" + (f", certificate of {len(r[1])} lines accepted" if want == "UNSAT" else ""))

print("### 3. the Lean kernel checks our certificates")
lake, lean_dir = shutil.which("lake"), os.path.join(HERE, "lean")
if lake and os.path.exists(os.path.join(lean_dir, ".lake", "build", "lib", "lean", "ZLrat.olean")):
    with tempfile.TemporaryDirectory() as td:
        body = ["import ZLrat", "namespace ZLrat"]
        for (N, k), name in (((9, 3), "zc93"), ((18, 4), "zc184")):
            p = os.path.join(td, name + ".lrat")
            open(p, "w").write(zlrat.to_text(certs[(N, k)]))
            out = subprocess.run([sys.executable, os.path.join(HERE, "lrat", "lrat2lean.py"), name, str(N), str(k), p],
                                 capture_output=True, text=True, check=True).stdout
            body += [l for l in out.splitlines() if not l.startswith("#print")]
        body += ["end ZLrat", "#print axioms ZLrat.zc93_unsat", "#print axioms ZLrat.zc184_unsat"]
        f = os.path.join(td, "ZcdclCheck.lean")
        open(f, "w").write("\n".join(body) + "\n")
        r = subprocess.run([lake, "env", "lean", f], cwd=lean_dir, capture_output=True, text=True, timeout=600)
        out = r.stdout + r.stderr
    check(r.returncode == 0 and out.count("does not depend on any axioms") == 2,
          "W(3,3) = 9 and W(3,4) = 18 from zcdcl's certificates: theorems of the kernel, empty axiom list"
          + ("" if r.returncode == 0 else f" ({out[-300:]})"))
else:
    print("  skip  the Lean kernel (lake or a built ZLrat not found here)")

print("### 4. the judge's CLASSICALLY TRUE by our search")
OPS = [" & ", " | ", " -> ", " <-> ", " ^ "]


def gen(r, atoms, d):
    if d == 0 or r.random() < 0.25:
        a = r.choice(atoms)
        return ("~" + a) if r.random() < .3 else a
    return "(" + gen(r, atoms, d - 1) + r.choice(OPS) + gen(r, atoms, d - 1) + ")"


rg = random.Random(11)
n = same = 0
while n < 3000:
    atoms = [f"x{i}" for i in range(rg.choice([6, 8, 10, 12]))]
    phi = formalize(gen(rg, atoms, rg.choice([4, 5, 6])))
    k = _kernel(_full(phi, {a: ("Z" if rg.random() < .75 else rg.choice("TF")) for a in _atoms(phi)}))
    n += 1
    same += ztljudge._stable_by_search(phi, k)[0] == zread_stable(phi, k)
check(same == n, f"{n} random claims: the search's CLASSICALLY TRUE equals the exact enumeration ({n - same} differ)")
y = [f"y{i}" for i in range(14)]
for f, want in (("(" + " ^ ".join(y) + ") <-> (" + " ^ ".join(reversed(y)) + ")", "UNEARNED, CLASSICALLY TRUE"),
                ("(" + " ^ ".join(y) + ") <-> ~(" + " ^ ".join(reversed(y)) + ")", "UNEARNED, CLASSICALLY FALSE")):
    d = ztljudge.judge(f, {a: "Z" for a in y})["disposition"]
    check(d == want, f"width 14 past zreach's cap: {d} (want {want}; was UNSEARCHED)")
y = [f"y{i}" for i in range(40)]
d = ztljudge.judge("(" + " ^ ".join(y) + ") <-> (" + " ^ ".join(reversed(y)) + ")", {a: "Z" for a in y})["disposition"]
check(d == "UNSEARCHED", f"xor of 40 <-> xor of 40: {d} (the searcher's limit, said as UNSEARCHED)")

if FAILS:
    print(f"ZCDCL RED: {len(FAILS)} failed")
    sys.exit(1)
print("ZCDCL GREEN")
