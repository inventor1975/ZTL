# -*- coding: utf-8 -*-
"""
Benacerraf — "What numbers could not be" (1965) and "Mathematical Truth" (1973), through the core.

The curator 2026-12-16 15:15 «Берем все… идем твоим курсом»; 15:18 «Заморозь свое предсказание. И делай.»
The prediction was frozen and committed BEFORE this file: dilemmas/benacerraf.PREDICTION.md
(sha256 dc82ce6d…, commit 74ba44a). Every section below prints its measurement next to the prediction it tests.

THE SKELETON, IN WORDS (settled before code).
  1965. Zermelo: 0 = {}, n+1 = {n}. Von Neumann: 0 = {}, n+1 = n ∪ {n}. Both give a correct arithmetic. Is 1 ∈ 3?
        Von Neumann says yes, Zermelo says no. If numbers were objects, one answer would be right; nothing decides.
  1973. Four premises that cannot all hold:
          S  uniform semantics — "there is a prime > 10" is true only if an object exists;
          A  those objects are abstract — outside space and time, acausal;
          E  knowledge needs a (causal) link between the knower and what is known;
          K  we have mathematical knowledge.
        S & A give inaccessible objects, E denies knowledge of the inaccessible, K says we have it.
        Platonism keeps S, A, K and gives up E ("intuition"); fictionalism gives up K.
  VR's reading (the store, VR-Numbers IV: "none is an object; each is a domain of applicability for operations";
        "a real in VR is an algorithm"; VRClassical/Meta/DoingNotBeing.lean: the operational boundary lies on
        DOING, not on being): replace S by S_op — "exists" = a construction yields a witness that a check accepts.
        The link E then holds with the executed check (a process in the world), and A is not needed.

WHAT THIS IS NOT. The move is not new: it is intuitionism / constructivism (Brouwer, Dummett, Chihara). What is ours
is the machine reading — which premise is a convention, which credit can ever be repaid (zredeem), and the price
paid in bivalence — each measured below.

Run:  python3 dilemmas/benacerraf.py
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))

from ztl import T, F, Z                                         # noqa: E402
from ztljudge import judge                                      # noqa: E402
from zredeem import stamp, ceiling                              # noqa: E402

N = 10
MISSES = []


def tell(tag, ok, text):
    print(f"   [{tag}] {'as predicted' if ok else 'MISS'}: {text}")
    if not ok:
        MISSES.append(f"{tag}: {text}")


# ------------------------------------------------------------------ 1965: two encodings
def zermelo(n):
    x = frozenset()
    for _ in range(n):
        x = frozenset([x])
    return x


def von_neumann(n):
    x = frozenset()
    for _ in range(n):
        x = x | frozenset([x])
    return x


ENC = {"vN": von_neumann, "Ze": zermelo}
SUCC = {"vN": lambda x: x | frozenset([x]), "Ze": lambda x: frozenset([x])}


def steps_from_zero(enc, x):
    """Read a number back THROUGH THE STRUCTURE only: count successor steps from 0."""
    y, k = frozenset(), 0
    while y != x:
        y, k = SUCC[enc](y), k + 1
        if k > 4 * N:
            raise ValueError("not a numeral")
    return k


def arithmetic_facts(enc):
    """Successor, addition, order — computed with the encoding's own successor, read back by the structure."""
    out = {}
    for a in range(N + 1):
        for b in range(N + 1):
            if a + b <= N:
                x = ENC[enc](a)
                for _ in range(b):
                    x = SUCC[enc](x)
                out[("plus", a, b)] = steps_from_zero(enc, x) == a + b
            out[("lt", a, b)] = steps_from_zero(enc, ENC[enc](a)) < steps_from_zero(enc, ENC[enc](b))
    return out


def sec1_what_numbers_could_not_be():
    print("-" * 72)
    print("1. 1965 — ZERMELO vs VON NEUMANN, n = 0..10")
    fa, fb = arithmetic_facts("vN"), arithmetic_facts("Ze")
    dis_ar = [k for k in fa if fa[k] != fb[k]]
    print(f"   arithmetic/order facts checked: {len(fa)}; disagreements between the encodings: {len(dis_ar)}")
    pairs = [(m, n) for n in range(N + 1) for m in range(n)]
    mem = {(m, n): (ENC["vN"](m) in ENC["vN"](n), ENC["Ze"](m) in ENC["Ze"](n)) for m, n in pairs}
    agree = [p for p in pairs if mem[p][0] == mem[p][1]]
    print(f"   membership 'm ∈ n', 0 <= m < n <= {N}: {len(pairs)} pairs; agree {len(agree)} "
          f"(all of them m = n-1: {all(n - m == 1 for m, n in agree)}); disagree {len(pairs) - len(agree)}")
    # the judge, with the encoding a dirty atom `vn` (T = von Neumann, F = Zermelo)
    claim = "(vn & fv) | (~vn & fz)"
    r_ar = judge(claim, {"vn": Z, "fv": T, "fz": T})            # an arithmetic fact: true in both
    r_mem = judge(claim, {"vn": Z, "fv": T, "fz": F})           # '1 ∈ 3': vN yes, Zermelo no
    print(f"   judge, encoding undeclared — arithmetic fact: {r_ar['disposition']}; "
          f"'1 ∈ 3': {r_mem['disposition']}, check named {sorted(r_mem.get('unverified', []))}")
    tell("P1a", len(dis_ar) == 0, f"{len(dis_ar)} arithmetic disagreements")
    tell("P1a-judge", r_ar["disposition"] == "EARNED", f"arithmetic fact with encoding dirty -> {r_ar['disposition']}")
    tell("P1b", (len(pairs), len(agree)) == (55, 10), f"{len(pairs)} pairs, {len(agree)} agree")
    tell("P1b-judge", r_mem["disposition"] == "OPEN" and "vn" in r_mem.get("unverified", []),
         f"'1 ∈ 3' with encoding dirty -> {r_mem['disposition']}")
    # AFTER THE PREDICTION (the P1a-judge miss, read 16.12 15:25): the judge said EARNED IF STABLE (now UNEARNED, CLASSICALLY TRUE), not EARNED —
    # `vn` occurs twice, so "true in every encoding" holds only if ONE encoding is used at every occurrence. Measured:
    # compute in Zermelo, compare with von Neumann's numeral — the arithmetic itself breaks.
    tot = bad = 0
    for a in range(N + 1):
        for c in range(N + 1 - a):
            x = ENC["Ze"](a)
            for _ in range(c):
                x = SUCC["Ze"](x)
            tot, bad = tot + 1, bad + (x != ENC["vN"](a + c))
    print(f"   (after the prediction) mixed encodings — computed in Zermelo, compared with von Neumann: "
          f"{tot} sums, {bad} wrong; right only where the result is 0 or 1 ({tot - bad}), where the two coincide")
    assert (tot, bad) == (66, 63)
    return r_ar, r_mem


# ------------------------------------------------------------------ 1973: the four premises
LAW = "((S & A & E) -> ~K)"
M4 = {"S": Z, "A": Z, "E": Z, "K": T}


def sec2_mathematical_truth():
    print("-" * 72)
    print("2. 1973 — THE FOUR PREMISES (K = T by an act: a checked proof ran; S, A, E dirty; the argument as a law)")
    pkg = judge(f"{LAW} & S & A & E & K", M4)
    drop = judge(f"({LAW} & K) -> (~S | ~A | ~E)", M4)
    alone = {a: judge(a, M4)["disposition"] for a in ("S", "A", "E", "K")}
    print(f"   all four together: {pkg['verdict']} {pkg['disposition']}, checks {sorted(pkg.get('unverified', []))}")
    print(f"   'one of S, A, E must go': {drop['verdict']} {drop['disposition']}")
    print(f"   each alone: {alone}")
    tell("P2a", pkg["disposition"] == "UNEARNED, CLASSICALLY FALSE", f"package -> {pkg['disposition']}")
    tell("P2b", drop["disposition"] == "UNEARNED, CLASSICALLY TRUE", f"'drop one' -> {drop['disposition']}")
    tell("P2c", alone == {"S": "OPEN", "A": "OPEN", "E": "OPEN", "K": "EARNED"}, f"alone -> {alone}")
    return pkg, drop, alone


# ------------------------------------------------------------------ repertoire: which credit can be repaid
def sec3_which_credit_can_be_repaid():
    print("-" * 72)
    print("3. WHICH CREDIT CAN EVER BE REPAID (zredeem: an atom is redeemable iff some act is defined over it)")
    # platonist: obj = the abstract object exists as S demands; intu = a non-causal contact (intuition) gives knowledge
    mp = {"obj": Z, "intu": Z, "K": T}
    rep_plato = set()                                  # no act is defined over an acausal object or over intuition
    cp = ceiling("obj & intu & K", mp, rep_plato)
    sp = {a: stamp(a, mp, rep_plato) for a in ("obj", "intu")}
    # VR: wit = a construction yields a witness the check accepts; ran = the check was executed (a process)
    mv = {"wit": Z, "ran": Z, "K": T}
    rep_vr = {"wit", "ran"}                            # acts exist: build the witness, run the checker
    cv = ceiling("wit & ran & K", mv, rep_vr)
    sv = {a: stamp(a, mv, rep_vr) for a in ("wit", "ran")}
    print(f"   platonist: stamps {sp}; ceiling frozen = {cp['ceiling_frozen']} "
          f"(earned futures {cp['earned_futures']}/{cp['futures']})")
    print(f"   VR:        stamps {sv}; ceiling frozen = {cv['ceiling_frozen']} "
          f"(earned futures {cv['earned_futures']}/{cv['futures']})")
    tell("P3a", set(sp.values()) == {"Z_PERMANENT"} and cp["ceiling_frozen"], f"platonist {sp}, frozen {cp['ceiling_frozen']}")
    tell("P3b", set(sv.values()) == {"Z_REDEEMABLE_STABLE"} and not cv["ceiling_frozen"],
         f"VR {sv}, frozen {cv['ceiling_frozen']}")
    return cp, cv


# ------------------------------------------------------------------ the price: bivalence
def is_prime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))


def sec4_the_price():
    print("-" * 72)
    print("4. THE PRICE OF THE VR ROUTE — BIVALENCE")
    w = next(n for n in range(11, 100) if is_prime(n))
    r_ex = judge("p", {"p": T if is_prime(w) and w > 10 else Z})
    lim = 10 ** 4
    fails = [n for n in range(4, lim + 1, 2) if not any(is_prime(p) and is_prime(n - p) for p in range(2, n // 2 + 1))]
    r_g = judge("G", {"G": Z})                          # checked up to lim: a finite check, not a proof
    r_bi = judge("G | ~G", {"G": Z})
    r_vr = judge("sop & ran & K", {"sop": Z, "ran": T, "K": T})
    print(f"   'there is a prime > 10': witness {w} checked -> {r_ex['disposition']}")
    print(f"   Goldbach checked for every even n <= {lim}: {len(fails)} failures; the universal claim -> {r_g['disposition']}")
    print(f"   'Goldbach or not' (G | ~G), G open: value {r_bi['verdict']}, {r_bi['disposition']}")
    print(f"   VR package with the reading of 'exists' left undeclared: {r_vr['disposition']}, "
          f"check named {sorted(r_vr.get('unverified', []))}")
    tell("P4a", w == 11 and r_ex["disposition"] == "EARNED", f"witness {w} -> {r_ex['disposition']}")
    tell("P4b", not fails and r_g["disposition"] == "OPEN", f"{len(fails)} failures, universal -> {r_g['disposition']}")
    tell("P4c", (r_bi["verdict"], r_bi["disposition"]) == ("F", "UNEARNED, CLASSICALLY TRUE"),
         f"G | ~G -> {r_bi['verdict']} {r_bi['disposition']}")
    tell("P4d", r_vr["disposition"] == "OPEN" and r_vr.get("unverified") == ["sop"],
         f"undeclared reading -> {r_vr['disposition']} {r_vr.get('unverified')}")


if __name__ == "__main__":
    sec1_what_numbers_could_not_be()
    sec2_mathematical_truth()
    sec3_which_credit_can_be_repaid()
    sec4_the_price()
    print("-" * 72)
    print(f"PREDICTION CHECK: {len(MISSES)} miss(es)" + ("" if not MISSES else ":"))
    for m in MISSES:
        print("   " + m)
    print("BENACERRAF DONE")
