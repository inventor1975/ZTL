# -*- coding: utf-8 -*-
"""
The doctrinal paradox and Condorcet's cycle through ZFL and the judge.

The curator 2026-12-22: find a paradox, mathematics first; a prediction, the freeze, then ZFL and the judge.
The prediction was frozen and committed BEFORE this file: dilemmas/voting.PREDICTION.md (sha256 7b914dbd…, commit
2dc32e4). Every section prints its measurement next to the prediction it tests; misses are reported as misses.

THE SKELETON, IN WORDS. Three judges on p, q and p & q: TT, TF, FT. The majority says p, says q, denies p & q.
  Condorcet: the majority has a > b, b > c, c > a. One shape: k sentences that cannot all hold, and every voter
  rejects one of them. "The majority said p" is proved by the ballots; "p" is not.
  UNEARNED, CLASSICALLY FALSE below is the classical verdict; what becomes of it when the words are dirty is V1++.

WHAT THIS IS NOT. Not new mathematics (List-Pettit 2002, Dietrich-List 2007, Dokow-Holzman 2010, Abramsky-Hardy 2012).
The quantum half (V4) is QZ/calib/voting_qz.py; the theorems for any number of voters (V5) are lean/ZQuota.lean.

Run:  python3 dilemmas/voting.py
"""
import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, ".."))

import zfl                                                      # noqa: E402

MISSES = []


def tell(tag, ok, text):
    print(f"   [{tag}] {'as predicted' if ok else 'MISS'}: {text}")
    if not ok:
        MISSES.append(f"{tag}: {text}")


# ------------------------------------------------------------------ the ZFL documents
def open_row(name, means):
    return {"name": name, "means": means, "status": "unverified"}


def ballot_row(name, means):
    return {"name": name, "means": means, "status": "verified", "ground": "ballots"}


COURT = [open_row("p", "there was a contract"), open_row("q", "it was breached"),
         ballot_row("mp", "the majority said p"), ballot_row("mq", "the majority said q"),
         ballot_row("mn", "the majority denied p and q together")]
CYCLE = [open_row("x", "a is better than b"), open_row("y", "b is better than c"), open_row("z", "c is better than a"),
         ballot_row("mx", "the majority ranks a over b"), ballot_row("my", "the majority ranks b over c"),
         ballot_row("mz", "the majority ranks c over a")]
ORDER = "~(x & y & z) & (x | y | z)"


def ask(rows, claim):
    r = zfl.run({"rows": rows, "claim": claim})
    if not r["ok"]:
        raise SystemExit(f"the document was refused: {r['issues']}")
    return r["report"]


def disposition(rows, claim):
    return ask(rows, claim)["judge"]["disposition"]


def sec1_court():
    print("-" * 72)
    print("V1. THE COURT — the ballots are verified, the case is not")
    j = ask(COURT, "p & q")["judge"]
    print(f"   'liable' (p & q): {j['disposition']}, to check: {sorted(j['unverified'])}")
    tell("V1a", j["disposition"] == "OPEN" and sorted(j["unverified"]) == ["p", "q"], j["disposition"])
    trusts = ["(mp -> p)", "(mq -> q)", "(mn -> ~(p & q))"]
    d = disposition(COURT, " & ".join(trusts))
    print(f"   'the majority is right each time': {d}")
    tell("V1b", d == "UNEARNED, CLASSICALLY FALSE", d)
    two = [disposition(COURT, " & ".join(t for i, t in enumerate(trusts) if i != k)) for k in range(3)]
    print(f"   any two of the three trusts: {two}")
    tell("V1c", two == ["OPEN"] * 3, str(two))
    bare = [{"name": n, "means": m, "status": "verified"} for n, m in (("p", "there was a contract"),
                                                                      ("q", "it was breached"))]
    r = zfl.run({"rows": bare, "claim": "p & q"})
    codes = sorted({i["code"] for i in r.get("issues", []) if i["level"] == "error"})
    credit = r["ok"] and "CREDIT" in str(r["report"]["judge"].get("disposition"))
    print(f"   p, q 'verified' with no ground: accepted = {r['ok']}, {codes}")
    tell("V1d", credit, f"expected ON CREDIT; ZFL refuses the document by form ({', '.join(codes)})")
    # Found after the miss, not predicted: the same words with a NAMED ground.
    named = [dict(x, ground="ballots") for x in bare]
    free = zfl.run({"rows": named, "claim": "p & q"})["report"]["judge"]["disposition"]
    held = zfl.run({"rows": [dict(x, ground="majority-says-so") for x in bare], "claim": "p & q",
                    "grounds": "contract, invoice"})["report"]["judge"]["disposition"]
    print(f"   (not predicted) the ballots written down as the ground of p and q: {free}; "
          f"with a declared list of accepted grounds that has no ballots: {held}")


def sec1b_grounds():
    """Added after the run, on the curator's question "did you lay the ZFL right?" (2026-12-22). Not predicted.
    In COURT the row mn reads "must not pay" as "not both". That step is the LAW, a premise of its own, and the
    document had it inside the meaning of a row. Here it is laid as a row."""
    print("-" * 72)
    print("V1+. THE GROUND THAT WAS MISSING — 'must not pay' means 'not both' only by the law")
    rows = [open_row("p", "there was a contract"), open_row("q", "it was breached"), open_row("r", "must pay"),
            ballot_row("mp", "the majority said p"), ballot_row("mq", "the majority said q"),
            ballot_row("mr", "the majority said: must not pay")]
    trusts = "(mp -> p) & (mq -> q) & (mr -> ~r)"
    bare = disposition(rows, trusts)
    law = {"name": "d", "means": "the law: pay exactly when p and q", "status": "verified", "ground": "statute"}
    full = disposition(rows + [law], f"{trusts} & d & (d -> (r <-> (p & q)))")
    print(f"   the majority is right on all three, the law not laid: {bare}; the law laid and grounded: {full}")
    # "No answer" is honest: honest = what is asserted has a ground (a definition, the author's); needed = today.
    claim = "(need -> ans) & (ans -> (gp & gq))"
    g = [open_row("gp", "'contract' is grounded in fact"), open_row("gq", "'breach' is grounded in fact")]

    def row(name, yes):
        return {"name": name, "means": name, "status": "verified" if yes else "refuted", "ground": "minutes"}
    got = {(a, n): disposition(g + [row("ans", a), row("need", n)], claim) for a in (0, 1) for n in (0, 1)}
    print(f"   no answer, not needed today: {got[0, 0]}; no answer, needed today: {got[0, 1]}; "
          f"an answer on dirty facts: {got[1, 0]} / {got[1, 1]}")


def sec1c_dirty():
    """Added on the curator's correction of 2026-12-22, 16:45: Z is a DIRTY parameter (not ours, it may change between
    two reads), not "one value we have not looked at". Not predicted. UNEARNED, CLASSICALLY FALSE above is the CLASSICAL verdict:
    it takes "contract" to mean one thing where it is voted on and where the law is applied. Here that is measured."""
    print("-" * 72)
    print("V1++. ONE WORD READ TWICE — the vote says it, the law uses it")
    votes = [ballot_row("mp", "the majority said p"), ballot_row("mq", "the majority said q"),
             ballot_row("mr", "the majority said: must not pay")]
    law = {"name": "d", "means": "the law: pay exactly when p and q", "status": "verified", "ground": "statute"}
    names = ("p", "q", "r")

    def court(same, marks=None):
        """`same`: the words that keep one value in the vote and in the law; the others are read anew in the law."""
        in_law = {n: n if n in same else n + "2" for n in names}
        rows = [open_row(n, n) for n in names] + [open_row(n + "2", n + " as read by the law") for n in names if n not in same]
        if marks:
            rows = [{"name": n, "means": n, "status": "verified" if v else "refuted", "ground": "checked"}
                    for n, v in marks.items()]
        return disposition(rows + votes + [law], "(mp -> p) & (mq -> q) & (mr -> ~r) & d & "
                           f"(d -> ({in_law['r']} <-> ({in_law['p']} & {in_law['q']})))")
    once = court(names)
    parts = {court(same) for k in range(3) for same in itertools.combinations(names, k)}
    clean = [court(names, dict(zip(names, v))) for v in itertools.product((1, 0), repeat=3)]
    print(f"   the three words keep one value: {once}; only two of them, one or none do: {sorted(parts)}; "
          f"cleaned, all {len(clean)} ways: {sorted(set(clean))}")


def sec2_cycle():
    print("-" * 72)
    print("V2. CONDORCET — the same document shape")
    trusts = ["(mx -> x)", "(my -> y)", "(mz -> z)"]
    d = disposition(CYCLE, " & ".join(trusts + [ORDER]))
    print(f"   three trusts and an order: {d}")
    tell("V2a", d == "UNEARNED, CLASSICALLY FALSE", d)
    two = [disposition(CYCLE, " & ".join([t for i, t in enumerate(trusts) if i != k] + [ORDER])) for k in range(3)]
    print(f"   any two trusts and an order: {two}")
    tell("V2b", two == ["OPEN"] * 3, str(two))


# ------------------------------------------------------------------ counting
def surviving_rules():
    """Issue by issue, 3 voters, unanimity kept, always an answer, output consistent on p, q, p & q."""
    ballots = list(itertools.product((1, 0), repeat=3))
    ix = {b: i for i, b in enumerate(ballots)}
    meet = {(b, c): ix[tuple(x & y for x, y in zip(b, c))] for b in ballots for c in ballots}
    rules = [(1,) + m + (0,) for m in itertools.product((1, 0), repeat=6)]
    out = []
    for fp in rules:
        for fq in rules:
            need = [set() for _ in ballots]
            for (b, c), d in meet.items():
                need[d].add(fp[ix[b]] & fq[ix[c]])
            if all(len(s) == 1 for s in need):
                fr = tuple(next(iter(s)) for s in need)
                if fr[0] == 1 and fr[7] == 0:
                    out.append((fp, fq, fr))
    return ballots, out


def meet_rules(n):
    ballots = list(itertools.product((1, 0), repeat=n))
    ix = {b: i for i, b in enumerate(ballots)}
    pairs = [(ix[b], ix[c], ix[tuple(x & y for x, y in zip(b, c))]) for b in ballots for c in ballots]
    return sum(all(f[d] == f[b] & f[c] for b, c, d in pairs)
               for f in ((1,) + m + (0,) for m in itertools.product((1, 0), repeat=len(ballots) - 2)))


def maj(votes):
    return sum(votes) * 2 > len(votes)


def sec3_counting():
    print("-" * 72)
    print("V3. COUNTING")
    ballots, live = surviving_rules()
    coalition = {tuple(int(all(b[i] for i in c)) for b in ballots)
                 for r in (1, 2, 3) for c in itertools.combinations(range(3), r)}
    same = all(a == b == c for a, b, c in live)
    print(f"   surviving rules {len(live)}; one rule for all three issues: {same}; "
          f"exactly the coalitions: {({a for a, _, _ in live}) == coalition}")
    tell("V3a", len(live) == 7 and same and {a for a, _, _ in live} == coalition, "7 rules = 7 non-empty coalitions")
    counts = [meet_rules(n) for n in (2, 3, 4)]
    print(f"   rules that preserve 'and', n = 2, 3, 4: {counts}")
    tell("V3b", counts == [3, 7, 15], str(counts))

    court = sum(maj([v[0] for v in pr]) and maj([v[1] for v in pr]) and not maj([v[0] & v[1] for v in pr])
                for pr in itertools.product(itertools.product((1, 0), repeat=2), repeat=3))
    orders = list(itertools.permutations("abc"))
    up = lambda o, s, t: o.index(s) < o.index(t)                # noqa: E731
    cyc = 0
    for pr in itertools.product(orders, repeat=3):
        w = [maj([up(o, s, t) for o in pr]) for s, t in ("ab", "bc", "ca")]
        cyc += all(w) or not any(w)
    print(f"   three voters, every profile once: doctrinal paradox {court}/64, Condorcet's cycle {cyc}/216")
    tell("V3c", (court, cyc) == (6, 12), f"{court}/64, {cyc}/216")

    bad = cases = 0
    for k in (2, 3, 4):
        kinds = [v for v in itertools.product((0, 1), repeat=k) if any(v)]           # what a voter rejects: never nothing
        for n in range(1, 7):
            least = min(max(map(sum, zip(*pr))) for pr in itertools.combinations_with_replacement(kinds, n))
            for r in range(0, n + 1):
                cases += 1
                bad += (least <= r) != (k * r >= n)
    print(f"   k impossible sentences, at most r rejections each: possible iff k*r >= n; {bad} exceptions in {cases}")
    tell("V3d", bad == 0, f"{bad} exceptions in {cases}")

    chain = [[i != j for j in range(10)] for i in range(10)]                         # agent i doubts link i only
    support = [sum(a[j] for a in chain) for j in range(10)]
    whole = sum(all(a) for a in chain)
    print(f"   a chain of 10 links, 10 agents: support of each link {set(support)}, agents who hold it all: {whole}")
    tell("V3e", set(support) == {9} and whole == 0, f"{whole} agents hold the whole chain")


if __name__ == "__main__":
    sec1_court()
    sec1b_grounds()
    sec1c_dirty()
    sec2_cycle()
    sec3_counting()
    print("-" * 72)
    print(f"PREDICTION CHECK: {len(MISSES)} miss(es)" + ("" if not MISSES else ":"))
    for m in MISSES:
        print("   " + m)
    print("VOTING DONE")
