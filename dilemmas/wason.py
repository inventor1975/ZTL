# -*- coding: utf-8 -*-
"""
Wason's four cards through ZFL and the judge: which cards must be turned?

The prediction was frozen and committed BEFORE this file: dilemmas/wason.PREDICTION.md (sha256 3fce57de…, commit
031bce7). Every section prints its measurement next to the prediction it tests; misses are reported as misses.

THE SKELETON. Four cards: A, K, 4, 7; a letter on one side, a number on the other. The rule: "a vowel on one side, then
an even number on the other". v = the letter is a vowel, e = the number is even. The visible side is verified (ground:
seen), the hidden one is not. A card must be turned when the judge does not settle the rule on it without the hidden side.

WHAT THIS IS NOT. Not an account of what happens in people's heads; the published answers are quoted, not explained.

Run:  python3 dilemmas/wason.py
"""
import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, ".."))

import zfl                                                      # noqa: E402

MISSES = []
CARDS = ("A", "K", "4", "7")
SEEN = {"A": ("v", True), "K": ("v", False), "4": ("e", True), "7": ("e", False)}
MEANS = {"v": "the letter is a vowel", "e": "the number is even"}


def tell(tag, ok, text):
    print(f"   [{tag}] {'as predicted' if ok else 'MISS'}: {text}")
    if not ok:
        MISSES.append(f"{tag}: {text}")


def rows(card, suffix=""):
    side, yes = SEEN[card]
    return [{"name": n + suffix, "means": f"{MEANS[n]} (card {card})", "status": "verified" if yes else "refuted",
             "ground": "seen"} if n == side else
            {"name": n + suffix, "means": f"{MEANS[n]} (card {card})", "status": "unverified"} for n in ("v", "e")]


def ask(doc_rows, claim):
    r = zfl.run({"rows": doc_rows, "claim": claim})
    if not r["ok"]:
        raise SystemExit(f"the document was refused: {r['issues']}")
    return r["report"]["judge"]["disposition"]


def reading(claim):
    """The judge on each card; the set to turn = where the answer is not settled."""
    got = {c: ask(rows(c), claim) for c in CARDS}
    settled = ("EARNED", "REFUTED")
    return got, "".join(c for c in CARDS if got[c] not in settled)


def show(name, claim, want, tag):
    got, turn = reading(claim)
    print(f"   {name:34s} {claim:22s} turn {turn or '-':5s} {got}")
    tell(tag, turn == want, f"turn {turn or 'nothing'}")
    return got


def sec1_if():
    print("-" * 72)
    print("W1. THE RULE AS 'IF'")
    got = show("if a vowel, then even", "v -> e", "A7", "W1a")
    if (got["K"], got["4"]) != ("EARNED", "EARNED"):
        tell("W1a", False, "K, 4 not EARNED")
    whole = " & ".join(f"(v{i} -> e{i})" for i in range(4))
    d = ask([r for i, c in enumerate(CARDS) for r in rows(c, str(i))], whole)
    hold = 0
    for hid in itertools.product((True, False), repeat=4):
        ok = True
        for c, h in zip(CARDS, hid):
            side, yes = SEEN[c]
            v, e = (yes, h) if side == "v" else (h, yes)
            ok &= (not v) or e
        hold += ok
    print(f"   the four cards at once: {d}; the rule holds in {hold} of 16 ways the hidden sides may be")
    tell("W1b", d == "OPEN" and hold == 4, f"{d}, {hold}/16")


def sec2_other_layings():
    print("-" * 72)
    print("W2. OTHER WAYS OF LAYING THE SAME WORDS")
    show("exactly when", "v <-> e", "AK47", "W2a")
    show("the converse", "e -> v", "K4", "W2b")
    got = show("look for an example", "v & e", "A4", "W2c")
    if (got["K"], got["7"]) != ("REFUTED", "REFUTED"):
        tell("W2c", False, "K, 7 not REFUTED")
    # The set-up not given: any side may carry a letter or a number. Side 1 is seen, side 2 is hidden.
    turn = ""
    for c in CARDS:
        side, yes = SEEN[c]
        facts = {"v1": side == "v" and yes, "e1": side == "e" and yes}
        doc = [{"name": n, "means": n, "status": "verified" if y else "refuted", "ground": "seen"} for n, y in facts.items()]
        doc += [{"name": n, "means": n, "status": "unverified"} for n in ("v2", "e2")]
        d = ask(doc, "(v1 -> e2) & (v2 -> e1)")
        turn += c if d not in ("EARNED", "REFUTED") else ""
    print(f"   the set-up not given (any side may be anything): turn {turn}")
    tell("W2d", turn == "AK7", f"turn {turn}")


# ------------------------------------------------------------------ parity
def turn_set(c):
    """c maps (v, e) to a truth value; a card is turned iff its hidden side can change the value."""
    out = ""
    for card in CARDS:
        side, yes = SEEN[card]
        ends = [c[(yes, h) if side == "v" else (h, yes)] for h in (True, False)]
        out += card if ends[0] != ends[1] else ""
    return out


def sec3_parity(quiet=False):
    worlds = list(itertools.product((True, False), repeat=2))
    sets = {}
    for vals in itertools.product((True, False), repeat=4):
        sets.setdefault(turn_set(dict(zip(worlds, vals))), []).append(vals)
    print("-" * 72)
    print("W3. PARITY — every two-valued connective as the meaning of the rule")
    odd = [s for s in sets if len(s) % 2]
    print(f"   16 connectives, {len(sets)} sets: {sorted(sets, key=lambda s: (len(s), s))}; odd ones: {len(odd)}")
    tell("W3a", not odd, f"odd sets {len(odd)}")
    neg = all(len(v) == 2 and v[0] == tuple(not x for x in v[1]) for v in sets.values())
    tell("W3b", len(sets) == 8 and neg, f"{len(sets)} sets, each from a connective and its negation: {neg}")
    # W3d: the reading that looks at the STATUS of v: it asks only where a vowel is seen.
    asks = "".join(c for c in CARDS if SEEN[c] == ("v", True) and ask(rows(c), "v -> e") == "OPEN")
    print(f"   'where a vowel is SEEN, the number must be even': turn {asks}")
    tell("W3d", asks == "A", f"turn {asks}")


def sec4_negated():
    print("-" * 72)
    print("W4. THE RULE WITH A NEGATION — 'if a vowel, then NOT an even number'")
    show("if a vowel, then not even", "v -> ~e", "A4", "W4a")
    show("look for an example", "v & ~e", "A7", "W4b")


def sec5_people():
    """Published counts, looked up AFTER the freeze. Card names are those of this stand: p = A, q = 4, not-q = 7."""
    print("-" * 72)
    print("W3c, W4c. WHAT PEOPLE ANSWERED")
    # Johnson-Laird and Wason 1970, four experiments, as printed in Wason and Shapiro 1971, Table I (n = 128).
    first = {"A4": 59, "A": 42, "A47": 9, "A7": 5, "others": 13}
    odd = sum(n for s, n in first.items() if s != "others" and len(s) % 2)
    n = sum(first.values())
    print(f"   1970, n = {n}: {first}; odd-sized at least {odd} = {odd / n:.1%} ('others' not split); correct {first['A7'] / n:.1%}")
    # Stahl, Klauer and Erdfelder 2008, Experiment 2, all 16 selections, as printed in Ragni, Kola and Johnson-Laird
    # (the overlines are lost in the text layer; only the SIZE of each selection is used here).
    by_size = {0: 6, 1: 92 + 18 + 7 + 43, 2: 99 + 20 + 6 + 22 + 7 + 6, 3: 2 + 2 + 2, 4: 19}
    m = sum(by_size.values())
    odd8 = by_size[1] + by_size[3]
    print(f"   2008, n = {m}: by size {by_size}; odd-sized {odd8} = {odd8 / m:.1%}")
    tell("W3c", odd / n >= 1 / 3 and odd8 / m >= 1 / 3, f"odd-sized answers {odd / n:.1%} and {odd8 / m:.1%}")
    # Wason and Evans 1975, Table 1: the same 24 people, 'if p then q' and 'if p then NOT q'.
    plain, negated = {"A4": 12, "A": 4, "A7": 0, "others": 8}, {"A4": 15, "A": 6, "A7": 0, "others": 3}
    print(f"   1975, n = 24: 'then q' {plain};  'then NOT q' {negated}")
    tell("W2c", max(first, key=first.get) == "A4", "A and 4 is the commonest answer to the plain rule")
    tell("W4c", negated["A4"] > 12 and negated["A7"] == 0,
         f"with NOT, {negated['A4']} of 24 still take A and 4; the 'example' reading asks for A and 7: {negated['A7']} of 24")


if __name__ == "__main__":
    sec1_if()
    sec2_other_layings()
    sec3_parity()
    sec4_negated()
    sec5_people()
    print("-" * 72)
    print(f"PREDICTION CHECK: {len(MISSES)} miss(es)" + ("" if not MISSES else ":"))
    for m in MISSES:
        print("   " + m)
    print("WASON DONE")
