# -*- coding: utf-8 -*-
"""
The continuum hypothesis — Gödel 1938, Cohen 1963, realism against the multiverse, through the core.

The curator 2026-12-16 15:15 «Берем все… идем твоим курсом»; 21:38 «Далее идем да твоим курсом».
The prediction was frozen and committed BEFORE this file: dilemmas/continuum.PREDICTION.md
(sha256 192a3fbd…, commit 0368663). Every section below prints its measurement next to the prediction it tests.

THE SKELETON, IN WORDS (settled before code; the full text is in the prediction).
  CH: every infinite set of reals is countable or the size of the reals. Gödel 1938: CH holds in L — ZFC cannot
  refute it. Cohen 1963: CH fails in a forcing extension — ZFC cannot prove it (both if ZFC is consistent).
  Gödel's realism: CH is true or false in the one universe V. Hamkins' multiverse: it holds in some universes and
  fails in others, with no further fact. The halves are not alike: "the reals are not countable" is an act (the
  diagonal); "nothing lies strictly between" quantifies over ALL subsets of ℝ — a description.
  VR's reading: for the sets acts produce (closed sets — branches of a tree an act enumerates; classically also
  Borel and analytic sets) the dichotomy is a known theorem (the perfect-set property); for arbitrary subsets it is
  dirt that no act repays.

WHAT THIS IS NOT. Not new mathematics, and not a new philosophical position: Feferman 2011 argued CH is not a
definite problem, Hamkins 2012 the multiverse. Ours is the machine reading — which atom is a parameter, which credit
can ever be repaid (zredeem). The choice-free and constructive status of the perfect-set theorem is NOT claimed.

Run:  python3 dilemmas/continuum.py
"""
import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, ".."))

from ztl import T, F, Z                                         # noqa: E402
from ztljudge import judge                                      # noqa: E402
from zredeem import stamp, ceiling                              # noqa: E402

VR_NUMBERS = os.path.join(HERE, "..", "..", "VR", "VRCycle", "VR", "Numbers")   # the VR repo, if checked out beside
MISSES = []


def tell(tag, ok, text):
    print(f"   [{tag}] {'as predicted' if ok else 'MISS'}: {text}")
    if not ok:
        MISSES.append(f"{tag}: {text}")


def vr_has(fname, names):
    """Which of the theorem names appear as `theorem <name>` in a VR lean file (None: the file is not here)."""
    path = os.path.join(VR_NUMBERS, fname)
    if not os.path.exists(path):
        return None
    text = open(path, encoding="utf-8").read()
    return {n: f"theorem {n} " in text for n in names}


# ------------------------------------------------------------------ C1: Cantor's half, by an act
def sec1_cantor():
    print("-" * 72)
    print("C1. CANTOR'S HALF — THE DIAGONAL (every list of k sequences of length k, k = 1..4)")
    lists = hits = 0
    for k in range(1, 5):
        for bits in itertools.product((0, 1), repeat=k * k):
            rows = [bits[i * k:(i + 1) * k] for i in range(k)]
            diag = tuple(1 - rows[i][i] for i in range(k))
            lists, hits = lists + 1, hits + (diag in rows)
    lean = vr_has("RealsUncountable.lean", ["reals_not_enumerable", "no_list_covers"])
    r = judge("unc", {"unc": T})
    print(f"   lists {lists}; the diagonal found in its own list {hits} times")
    print(f"   VR lean RealsUncountable: {lean}")
    print(f"   judge, 'the reals are not countable' marked T by that act: {r['disposition']}")
    tell("C1a", (lists, hits) == (66066, 0), f"{lists} lists, diagonal in list {hits} times")
    if lean is not None:
        tell("C1-lean", all(lean.values()), f"theorems in VR lean: {lean}")
    tell("C1b", r["disposition"] == "EARNED", f"-> {r['disposition']}")


# ------------------------------------------------------------------ C2: the universe as a dirty atom
CH = "((u & cL) | (~u & cC))"
MU = {"u": Z, "cL": T, "cC": F}


def sec2_godel_cohen():
    print("-" * 72)
    print("C2. GÖDEL 1938 / COHEN 1963 — u = which universe (T: L, F: a Cohen extension); cL = T, cC = F by proofs")
    r_ch = judge(CH, MU)
    r_bi = judge(f"{CH} | ~{CH}", MU)
    laws = "(con -> ~pn) & (con -> ~pc)"
    mi = {"con": Z, "pc": Z, "pn": Z}
    r_ind = judge(f"({laws} & con) -> (~pc & ~pn)", mi)
    r_dec = judge(f"({laws}) -> (~pc & ~pn)", mi)
    print(f"   'CH', universe undeclared: {r_ch['verdict']} {r_ch['disposition']}, checks {sorted(r_ch.get('unverified', []))}")
    print(f"   'CH or not CH': {r_bi['verdict']} {r_bi['disposition']}")
    print(f"   independence as a law (con = Con(ZFC) dirty): {r_ind['verdict']} {r_ind['disposition']}")
    print(f"   'ZFC decides neither' under the laws: {r_dec['verdict']} {r_dec['disposition']}, "
          f"checks {sorted(r_dec.get('unverified', []))}")
    tell("C2a", r_ch["disposition"] == "OPEN" and "u" in r_ch.get("unverified", []), f"CH -> {r_ch['disposition']}")
    tell("C2b", r_bi["disposition"] == "UNEARNED, CLASSICALLY TRUE", f"CH | ~CH -> {r_bi['disposition']}")
    tell("C2c", r_ind["disposition"] == "UNEARNED, CLASSICALLY TRUE", f"independence law -> {r_ind['disposition']}")
    tell("C2d", r_dec["disposition"] == "OPEN" and "con" in r_dec.get("unverified", []),
         f"decides neither -> {r_dec['disposition']} {sorted(r_dec.get('unverified', []))}")
    # AFTER THE PREDICTION (the C2d miss, read 16.12 21:55): the judge said ON CREDIT, not OPEN — the value is T now,
    # and some completion kills it. Which ones, measured: every completion of (con, pc, pn) that makes it F.
    kills = [c for c in itertools.product("TF", repeat=3)
             if judge(f"({laws}) -> (~pc & ~pn)", dict(zip(("con", "pc", "pn"), (T if v == "T" else F for v in c))))["verdict"] == "F"]
    print(f"   (after the prediction) completions (con, pc, pn) that kill 'decides neither': {kills} — every one has con = F:"
          " an inconsistent ZFC proves everything, CH included. The credit is Con(ZFC), named; OPEN was the coarser word.")
    assert kills and all(c[0] == "F" for c in kills)


# ------------------------------------------------------------------ C3: realism against the multiverse
def sec3_realism_multiverse():
    print("-" * 72)
    print("C3. REALISM AGAINST THE MULTIVERSE (zredeem: an atom is redeemable iff some act is defined over it)")
    mr = {"chV": Z}
    sr = stamp("chV", mr, set())                       # no act decides CH in V: Lévy–Solovay; new axioms = programmes
    cr = ceiling("chV", mr, set())
    rm = judge("cL & ~cC", {"cL": T, "cC": F})
    print(f"   realist 'CH in V': stamp {sr}; ceiling frozen = {cr['ceiling_frozen']} "
          f"(earned futures {cr['earned_futures']}/{cr['futures']})")
    print(f"   multiverse 'CH in L and not CH in the extension': {rm['disposition']}, "
          f"checks {sorted(rm.get('unverified', []))}")
    tell("C3a", sr == "Z_PERMANENT" and cr["ceiling_frozen"], f"realist {sr}, frozen {cr['ceiling_frozen']}")
    tell("C3b", rm["disposition"] == "EARNED" and not rm.get("unverified"), f"multiverse -> {rm['disposition']}")


# ------------------------------------------------------------------ C4: VR's reading
def sec4_vr():
    print("-" * 72)
    print("C4. VR — WHICH SUBSETS OF ℝ DO ACTS MAKE")
    lean = vr_has("RealsOmniscience.lean", ["wlpo_of_zero_test", "lpo_of_sign_test"])
    print(f"   VR lean RealsOmniscience (zero test => WLPO, sign test => LPO): {lean}")
    m = {"unc": T, "chcl": T, "chall": Z}
    r_cl = judge("chcl", m)
    s_all = stamp("chall", m, set())
    c_pkg = ceiling("unc & chcl & chall", m, set())
    r_act = judge("unc & chcl", m)
    print(f"   'CH for the closed sets' (perfect-set dichotomy) marked T: {r_cl['disposition']}")
    print(f"   'CH for all subsets', no act: stamp {s_all}; package with it: ceiling frozen = {c_pkg['ceiling_frozen']}")
    print(f"   'not countable & CH for the closed sets': {r_act['disposition']}")
    if lean is None:                                   # the VR repo is not checked out beside this one (e.g. CI)
        print("   [C4a] UNMEASURED here: VR/VRCycle is not beside ZTL — the check runs where it is")
    else:
        tell("C4a", all(lean.values()), f"theorems in VR lean: {lean}")
    tell("C4b", r_cl["disposition"] == "EARNED", f"CH-closed -> {r_cl['disposition']}")
    tell("C4c", s_all == "Z_PERMANENT" and c_pkg["ceiling_frozen"] and r_act["disposition"] == "EARNED",
         f"CH-all {s_all}, frozen {c_pkg['ceiling_frozen']}, act part {r_act['disposition']}")


if __name__ == "__main__":
    sec1_cantor()
    sec2_godel_cohen()
    sec3_realism_multiverse()
    sec4_vr()
    print("-" * 72)
    print(f"PREDICTION CHECK: {len(MISSES)} miss(es)" + ("" if not MISSES else ":"))
    for m in MISSES:
        print("   " + m)
    print("CONTINUUM DONE")
