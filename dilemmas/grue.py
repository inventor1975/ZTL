# -*- coding: utf-8 -*-
"""
Goodman's grue (Fact, Fiction, and Forecast, 1955) through the core.

The curator 2026-12-16 15:15 «Берем все… идем твоим курсом»; 22:22 «Едем далее».
The prediction was frozen and committed BEFORE this file: dilemmas/grue.PREDICTION.md (sha256 1c97bd38…, commit
5144a90). Every section prints its measurement next to the prediction it tests; misses are reported as misses.

THE SKELETON, IN WORDS (settled before code; the full text is in the prediction).
  grue = observed before t and green, or not and blue. Every emerald seen so far is green — and grue; the same
  evidence confirms two laws that disagree after t, and green is definable from grue/bleen by the same shape.
  Both languages are laid (the house rule: every reading), one object's atoms: o = observed before t, g = green
  (blue = ~g), u = grue = (o <-> g), and back g = (o <-> u).

WHAT THIS IS NOT. Not a solution of induction and not new: Goodman's symmetry, Carnap's qualitative predicates,
Quine's natural kinds, the instrument reading are the literature's. The stamps of §3b and §4 follow from the
declared repertoire of acts — a modelling step, said, not a discovery.

Run:  python3 dilemmas/grue.py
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
B = {"T": T, "F": F}


def tell(tag, ok, text):
    print(f"   [{tag}] {'as predicted' if ok else 'MISS'}: {text}")
    if not ok:
        MISSES.append(f"{tag}: {text}")


def earned(d):
    return d.startswith("EARNED")


# ------------------------------------------------------------------ G1: what the evidence earns
N, K = 6, 3
GREEN_ALL = " & ".join(f"g{i}" for i in range(1, N + 1))
GRUE_ALL = " & ".join([f"g{i}" for i in range(1, K + 1)] + [f"~g{i}" for i in range(K + 1, N + 1)])


def sec1_evidence():
    print("-" * 72)
    print(f"G1. THE EVIDENCE — {N} emeralds, the first {K} observed before t, all green")
    future = [f"g{i}" for i in range(K + 1, N + 1)]
    seen = {f"g{i}": T for i in range(1, K + 1)}
    worlds = [dict(seen, **{a: B[v] for a, v in zip(future, c)}) for c in itertools.product("TF", repeat=len(future))]
    n_green = sum(judge(GREEN_ALL, w)["verdict"] == "T" for w in worlds)
    n_grue = sum(judge(GRUE_ALL, w)["verdict"] == "T" for w in worlds)
    print(f"   worlds consistent with the evidence {len(worlds)}; 'all green' holds in {n_green}, 'all grue' in {n_grue}")
    tell("G1a", (len(worlds), n_green, n_grue) == (8, 1, 1), f"{len(worlds)} worlds, green {n_green}, grue {n_grue}")

    dirty = dict(seen, **{a: Z for a in future})
    r4 = judge("g4", dirty)
    print(f"   'emerald 4 is green': {r4['verdict']} {r4['disposition']}, checks {r4.get('unverified')}")
    tell("G1b", r4["disposition"] == "OPEN" and "g4" in r4.get("unverified", []), f"-> {r4['disposition']}")

    rg, ru = judge(GREEN_ALL, dirty), judge(GRUE_ALL, dirty)
    print(f"   'all green': {rg['verdict']} {rg['disposition']};  'all grue': {ru['verdict']} {ru['disposition']}")
    tell("G1c", not earned(rg["disposition"]) and not earned(ru["disposition"]),
         f"green -> {rg['disposition']}, grue -> {ru['disposition']}")

    either = f"({GREEN_ALL}) | ({GRUE_ALL})"
    re_ = judge(either, dirty)
    kills = sum(judge(either, w)["verdict"] == "F" for w in worlds)
    print(f"   'all green or all grue': {re_['verdict']} {re_['disposition']}; killing completions {kills}/{len(worlds)}")
    tell("G1d", not earned(re_["disposition"]) and kills == 6, f"-> {re_['disposition']}, killers {kills}/8")


# ------------------------------------------------------------------ G2: the dictionary
CLAIMS = ["g", "~g", "o -> g", "o & g", "g | ~g", "(o -> g) & (~o -> ~g)"]


def translate(claim):
    """green language -> grue language: every g becomes (o <-> u)."""
    return claim.replace("g", "(o <-> u)")


def sec2_dictionary():
    print("-" * 72)
    print("G2. THE DICTIONARY — g := (o <-> u); u marked by the value of (o <-> g), or Z when g is dirty")
    clean_dis, dirty_dis, dirty_rows = 0, 0, []
    for o, g in itertools.product((T, F, Z), repeat=2):
        if o == Z:
            continue                                   # the date of the observation is a record, read as clean
        u = Z if g == Z else (T if o == g else F)
        for c in CLAIMS:
            a = judge(c, {"o": o, "g": g})
            b = judge(translate(c), {"o": o, "u": u})
            same = (a["verdict"], a["disposition"]) == (b["verdict"], b["disposition"])
            if g == Z:
                dirty_dis += not same
                if not same:
                    dirty_rows.append(f"o={o} g=Z  {c!r}: {a['verdict']} {a['disposition']}  vs  "
                                      f"{b['verdict']} {b['disposition']}")
            else:
                clean_dis += not same
    print(f"   clean markings: {clean_dis} disagreements over {4 * len(CLAIMS)}; "
          f"colour dirty: {dirty_dis} over {2 * len(CLAIMS)}")
    for r in dirty_rows:
        print("      " + r)
    tell("G2a", clean_dis == 0, f"clean disagreements {clean_dis}")
    tell("G2b", dirty_dis > 0, f"dirty-colour disagreements {dirty_dis}")


# ------------------------------------------------------------------ G3: the act
def sec3_act():
    print("-" * 72)
    print("G3. THE ACT — an instrument reads the physical state s; does its output depend on the date o?")
    green_flips = grue_flips = 0
    for s in (T, F):
        g_out = [judge("s", {"s": s, "o": o})["verdict"] for o in (T, F)]
        u_out = [judge("(o <-> s)", {"s": s, "o": o})["verdict"] for o in (T, F)]
        green_flips += g_out[0] != g_out[1]
        grue_flips += u_out[0] != u_out[1]
    print(f"   flip the date, sample fixed: green detector changes {green_flips}/2, grue detector {grue_flips}/2")
    tell("G3a", (green_flips, grue_flips) == (0, 2), f"green {green_flips}/2, grue {grue_flips}/2")
    m = {"tind": Z}
    s_t = stamp("tind", m, {"tind"})               # the act: measure the same sample before and after t
    c_t = ceiling("tind", m, {"tind"})
    print(f"   'the output does not depend on the date': {s_t}; ceiling frozen = {c_t['ceiling_frozen']}"
          "  (the act is dated: it cannot be done before t)")
    tell("G3b", s_t == "Z_REDEEMABLE_STABLE" and not c_t["ceiling_frozen"], f"{s_t}, frozen {c_t['ceiling_frozen']}")


# ------------------------------------------------------------------ G4: which credit an act repays
def sec4_credit():
    print("-" * 72)
    print("G4. WHICH CREDIT AN ACT REPAYS")
    s4 = stamp("g4", {"g4": Z}, {"g4"})            # look at emerald 4
    m = {"forever": Z}
    s_f = stamp("forever", m, set())               # no finite act covers every future emerald
    c_f = ceiling("forever", m, set())
    print(f"   'emerald 4 is green': {s4};  'all emeralds, forever': {s_f}, ceiling frozen = {c_f['ceiling_frozen']}")
    tell("G4a", s4 == "Z_REDEEMABLE_STABLE", s4)
    tell("G4b", s_f == "Z_PERMANENT" and c_f["ceiling_frozen"], f"{s_f}, frozen {c_f['ceiling_frozen']}")


if __name__ == "__main__":
    sec1_evidence()
    sec2_dictionary()
    sec3_act()
    sec4_credit()
    print("-" * 72)
    print(f"PREDICTION CHECK: {len(MISSES)} miss(es)" + ("" if not MISSES else ":"))
    for m in MISSES:
        print("   " + m)
    print("GRUE DONE")
