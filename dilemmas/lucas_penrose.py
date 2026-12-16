# -*- coding: utf-8 -*-
"""
Lucas–Penrose — "Minds, Machines and Gödel" (1961), "The Emperor's New Mind" (1989), "Shadows of the Mind" (1994),
through the core.

The curator 2026-12-16 15:15 «Берем все… идем твоим курсом»; 21:57 «Тогда едем дальше».
The prediction was frozen and committed BEFORE this file: dilemmas/lucas_penrose.PREDICTION.md
(sha256 12a71533…, commit 3ea9628). Every section below prints its measurement next to the prediction it tests.

THE SKELETON, IN WORDS (settled before code; the full text is in the prediction).
  For any machine M offered as the mind, G_M is not provable by M, yet "we see" it is true; so the mind is not M.
  The catch (Putnam 1960, Benacerraf 1967, Feferman, Shapiro): G_M ↔ Con(M), so "seeing G_M" is knowing M is
  consistent; and if the mind were M, knowing its own consistency would make M inconsistent (Gödel II). What survives
  is Gödel's disjunction (1951): the mind is not any machine, or there are absolutely undecidable problems.
  The machine reading: a law plus ONE credit, kc = "the mind knows its own consistency" — and no act can repay it.

WHAT THIS IS NOT. Not new: Benacerraf 1967's dilemma read by the judge. Not a verdict on whether the mind is a
machine — the stand measures what the argument rests on, not its conclusion.

Run:  python3 dilemmas/lucas_penrose.py
"""
import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, ".."))

from ztl import T, F, Z                                         # noqa: E402
from ztljudge import judge                                      # noqa: E402
from zredeem import stamp, ceiling                              # noqa: E402

MISSES = []


def tell(tag, ok, text):
    print(f"   [{tag}] {'as predicted' if ok else 'MISS'}: {text}")
    if not ok:
        MISSES.append(f"{tag}: {text}")


def killers(text, atoms):
    """Every clean completion of the atoms that makes the claim F."""
    out = []
    for combo in itertools.product("TF", repeat=len(atoms)):
        m = {a: (T if v == "T" else F) for a, v in zip(atoms, combo)}
        if judge(text, m)["verdict"] == "F":
            out.append(dict(zip(atoms, combo)))
    return out


# ------------------------------------------------------------------ L1: the diagonal, cited
def sec1_diagonal():
    print("-" * 72)
    print("L1. THE DIAGONAL — Lawvere's scheme in this repository's lean")
    path = os.path.join(HERE, "..", "lean", "ZLawvere.lean")
    text = open(path, encoding="utf-8").read() if os.path.exists(path) else ""
    have = {n: f"theorem {n} " in text for n in ("lawvere", "cantor")}
    print(f"   lean/ZLawvere.lean: {have}")
    tell("L1a", all(have.values()), f"theorems {have}")


# ------------------------------------------------------------------ L2: Lucas's argument
LAWS = "(con -> ~pG) & ((G -> con) & (con -> G)) & ((eq & kc) -> ~con) & (kc -> con)"
ATOMS = ("con", "pG", "G", "kc", "eq")
DIRTY = {a: Z for a in ATOMS}


def sec2_lucas():
    print("-" * 72)
    print("L2. LUCAS'S ARGUMENT — the laws (Gödel I, G ↔ Con, Gödel II for the mind as M, factivity) and one credit")
    r_with = judge(f"({LAWS} & kc) -> ~eq", DIRTY)
    r_luc = judge(f"({LAWS}) -> ~eq", DIRTY)
    k_luc = killers(f"({LAWS}) -> ~eq", ATOMS)
    r_ben = judge(f"({LAWS}) -> (~eq | ~kc)", DIRTY)
    print(f"   with the knowledge kc: {r_with['verdict']} {r_with['disposition']}")
    print(f"   Lucas's conclusion, kc dirty: {r_luc['verdict']} {r_luc['disposition']}; "
          f"killing completions {len(k_luc)}, kc in them: {sorted({k['kc'] for k in k_luc})}")
    print(f"   Benacerraf 1967, 'not M, or does not know its consistency': {r_ben['verdict']} {r_ben['disposition']}")
    tell("L2a", r_with["disposition"] == "EARNED IF STABLE", f"with kc -> {r_with['disposition']}")
    tell("L2b", (r_luc["verdict"], r_luc["disposition"]) == ("T", "ON CREDIT") and k_luc
         and all(k["kc"] == "F" for k in k_luc),
         f"Lucas -> {r_luc['verdict']} {r_luc['disposition']}, killers' kc {sorted({k['kc'] for k in k_luc})}")
    tell("L2c", r_ben["disposition"] == "EARNED IF STABLE", f"Benacerraf -> {r_ben['disposition']}")
    # CONTROL (added after the run, not a prediction): drop Gödel II from the laws — the knowledge kc no longer
    # forces "the mind is not M"; the law is what carries the argument, not the shape of the formula.
    no_g2 = LAWS.replace(" & ((eq & kc) -> ~con)", "")
    r_ctl = judge(f"({no_g2} & kc) -> ~eq", DIRTY)
    print(f"   control, Gödel II removed, with kc: {r_ctl['verdict']} {r_ctl['disposition']}")
    assert no_g2 != LAWS and not r_ctl["disposition"].startswith("EARNED")


# ------------------------------------------------------------------ L3: Gödel's disjunction
def sec3_godel_disjunction():
    print("-" * 72)
    print("L3. GÖDEL'S DISJUNCTION (1951) — mm = the mind is some machine; ab = absolutely undecidable problems exist")
    law = "(mm -> ab)"
    m = {"mm": Z, "ab": Z}
    r_dis = judge(f"{law} -> (~mm | ab)", m)
    r_mm = judge(f"{law} -> ~mm", m)
    r_ab = judge(f"{law} -> ab", m)
    print(f"   the disjunction: {r_dis['verdict']} {r_dis['disposition']}")
    print(f"   'the mind is no machine' alone: {r_mm['verdict']} {r_mm['disposition']}; "
          f"'absolutely undecidable problems exist' alone: {r_ab['verdict']} {r_ab['disposition']}")
    tell("L3a", r_dis["disposition"] == "EARNED IF STABLE", f"disjunction -> {r_dis['disposition']}")
    tell("L3b", "EARNED" not in (r_mm["disposition"], r_ab["disposition"])
         and not r_mm["disposition"].startswith("EARNED") and not r_ab["disposition"].startswith("EARNED"),
         f"halves -> {r_mm['disposition']}, {r_ab['disposition']}")


# ------------------------------------------------------------------ L4: which credit can be repaid
def sec4_credit():
    print("-" * 72)
    print("L4. WHICH CREDIT CAN EVER BE REPAID (zredeem)")
    m = {"kc": Z, "eq": Z}
    s_kc = stamp("kc", m, set())                       # no act verifies "the mind knows its own consistency"
    c_lp = ceiling("kc & ~eq", m, set())
    mi = {"inc": Z}
    s_inc = stamp("inc", mi, {"inc"})                  # an act exists: find a contradiction and show it
    c_inc = ceiling("inc", mi, {"inc"})
    print(f"   kc: {s_kc}; Lucas–Penrose package ceiling frozen = {c_lp['ceiling_frozen']} "
          f"(earned futures {c_lp['earned_futures']}/{c_lp['futures']})")
    print(f"   'M is inconsistent': {s_inc}; ceiling frozen = {c_inc['ceiling_frozen']} "
          f"(earned futures {c_inc['earned_futures']}/{c_inc['futures']})")
    tell("L4a", s_kc == "Z_PERMANENT" and c_lp["ceiling_frozen"], f"kc {s_kc}, frozen {c_lp['ceiling_frozen']}")
    tell("L4b", s_inc == "Z_REDEEMABLE_STABLE" and not c_inc["ceiling_frozen"],
         f"inc {s_inc}, frozen {c_inc['ceiling_frozen']}")


if __name__ == "__main__":
    sec1_diagonal()
    sec2_lucas()
    sec3_godel_disjunction()
    sec4_credit()
    print("-" * 72)
    print(f"PREDICTION CHECK: {len(MISSES)} miss(es)" + ("" if not MISSES else ":"))
    for m in MISSES:
        print("   " + m)
    print("LUCAS-PENROSE DONE")
