# -*- coding: utf-8 -*-
"""
Two generals (Akkoyunlu, Ekanadham, Huber 1975; Gray 1978) and the e-mail game (Rubinstein 1989).

Two armies win only if they attack together and talk by messengers who may be caught: no number of confirmations
makes each general sure of the other. Rubinstein put numbers on it: with any chance of a lost message, however
small, and any finite exchange, both players take the safe action - "almost common knowledge" acts as none.

The laying and the prediction were written and frozen first: generals.PREDICTION.md (+ .sha256). The stand asks the
corpus's question - WHO PAID for each level of "he knows that I know" - with every delivery laid as a row of its own.

MEASURED 2026-12-24 (prediction frozen first, ZTL fcc26c3; 9 lines, all hold; one laying of mine refused):
  G1  a ledger with c receipts, c = 0..8: every level up to c EARNED, level c + 1 OPEN; what_to_check gives [d(c+1)]
      as the POSSIBLE set and says there is no guaranteed one (the check may also show the message was lost).
      Always one more delivery, whatever c is.
  G2  threshold protocols, 64 pairs (a, b), runs 0..9: 0 pairs without a run in which exactly one general attacks;
      176 such runs in all (= the sum of |a' - b'|, predicted).
  G3  the pair `attA := okA & attB`, `attB := okB & attA`: UNDERDETERMINED. `attA & attB` OPEN, under the two
      stipulations EARNED and REFUTED. `attA <-> attB` OPEN, EARNED under each stipulation: that they act alike is
      settled, which way takes a stipulation - an agreement made beforehand.
  G4  component kinds in the logic documents: DOWNSTREAM, INPUT, UNDERDETERMINED. No PARADOX.
  E1  Joanna with no message, A better than B: EARNED at eps = 1/10, 1/100, 1/1000 and on [0.001, 0.5].
  E2  the unanswered sender, B worse than A: EARNED at the three eps with either form of z; on the interval EARNED
      with z = 1/(2 - eps) and OPEN with z = eps/(eps + (1 - eps)*eps) (a quotient whose sides share eps is read wide).
  E3  at eps = 0: with the uncancelled z the judge says E - "0/0: every c satisfies c*0 = 0 - checking cannot settle
      it; a value must be stipulated"; with the cancelled z EARNED. zsteps on the cancelling step: REFUTED, gained
      x = 0 (seen before the freeze: a record, no prediction).
  E4  p1*2 == 1.02 and p1*2 + p2*2 == 2: EARNED. (First laid with bare numbers and no rows: refused by the door, my
      laying; laid again with the priors as rows after the run.)
  E5  with the penalty -1 in place of -4: REFUTED at the three eps - the result rests on the size of the penalty too.

WHAT THIS IS NOT: anything new about the two problems. The judge repeats the known diagnosis in the corpus's terms:
a delivery "almost certain" is a dirty row, and no number of them earns the next level; both ends of the story come
out as a STIPULATION - which way the pair acts, and what the unanswered sender believes when nothing can be lost.

Run:  python3 dilemmas/generals.py
"""
import json
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import zfl                                                      # noqa: E402
import zsteps                                                   # noqa: E402

OUT = []
DEPTH = 10                      # deliveries a ledger names: d1..d10


def logic(tag, rows, claim):
    r = zfl.run({"rows": rows, "claim": claim})
    if not r.get("ok"):
        a = {"refused": [(i.get("code"), i.get("hint")) for i in r.get("issues", []) if i.get("level") == "error"]}
    else:
        rep = r["report"]; j = rep["judge"]; w = rep.get("what_to_check") or {}
        a = {"disposition": j["disposition"], "why": j.get("why"),
             "kinds": sorted({c["kind"] for c in (rep.get("passport") or [])}),
             "passport": [(c.get("kind"), c.get("names") or c.get("members"), c.get("note") or c.get("why")) for c in (rep.get("passport") or [])
                          if c.get("kind") not in ("INPUT", "DOWNSTREAM", "GROUNDED")],
             "to_earn": (w.get("EARNED") or {}).get("guaranteed") if isinstance(w.get("EARNED"), dict) else w.get("EARNED"),
             "what_to_check": w, "stipulation": j.get("stipulation")}
    OUT.append({"tag": tag, "claim": claim, **{k: v for k, v in a.items() if k != "what_to_check"}}); return a


def number(tag, rows, claim):
    r = zfl.run({"rows": rows, "claim": claim})
    if not r.get("ok"):
        a = {"disposition": "REFUSED", "refused": [(i.get("code"), i.get("hint")) for i in r.get("issues", []) if i.get("level") == "error"]}
    else:
        n = r["report"]["numeric"]
        a = {"disposition": n["disposition"], "next": (n.get("next_check") or [])[:2], "log": (n.get("log") or [])[:2]}
    OUT.append({"tag": tag, "claim": claim, **a}); return a


# ---------------------------------------------------------------- the generals
def ledger(c):
    """a general with receipts for the first c deliveries"""
    rows = []
    for k in range(1, DEPTH + 1):
        means = f"message {k} arrived"
        rows.append({"name": f"d{k}", "status": "verified", "ground": f"receipt-{k}", "means": means} if k <= c
                    else {"name": f"d{k}", "status": "unverified", "means": means})
    for j in range(1, DEPTH + 1):
        rows.append({"name": f"k{j}", "status": "defined", "ground": " & ".join(f"d{i}" for i in range(1, j + 1)),
                     "means": f"knowledge of the plan, {j} levels deep"})
    return rows


def run_generals():
    verdict = {}                                   # (receipts, level) -> disposition, each judged once
    ok = True
    for c in range(0, 9):
        earned = []
        for j in range(1, c + 2):
            a = logic(f"G1 c={c}", ledger(c), f"k{j}")
            verdict[(c, j)] = a["disposition"]
            if j <= c:
                earned.append(a["disposition"])
        nxt = a
        ok = ok and all(e == "EARNED" for e in earned) and nxt["disposition"] == "OPEN"
        if c in (0, 1, 2, 5, 8):
            print(f"G1  ledger with {c} receipts: k1..k{c} ->", sorted(set(earned)) or "-", f"| k{c+1} ->", nxt["disposition"],
                  "| what to check:", json.dumps(nxt["what_to_check"], default=str)[:150])
    print("G1  all nine ledgers as predicted (levels up to the receipts EARNED, the next one OPEN):", ok)

    def level(c, j):
        if (c, j) not in verdict:
            verdict[(c, j)] = logic(f"G2 c={c}", ledger(c), f"k{j}")["disposition"]
        return verdict[(c, j)]
    receipts = lambda n: ((n if n % 2 == 0 else n - 1), (n if n % 2 == 1 else max(n - 1, 0)))     # (A's, B's) in run n
    total, none, sample = 0, 0, []
    for a in range(1, 9):
        for b in range(1, 9):
            bad = []
            for n in range(0, 10):
                ca, cb = receipts(n)
                if (level(ca, a) == "EARNED") != (level(cb, b) == "EARNED"):
                    bad.append(n)
            total += len(bad); none += (not bad)
            if (a, b) in ((1, 1), (2, 1), (4, 5), (8, 8)):
                sample.append(f"a={a}, b={b}: runs {bad}")
    print(f"G2  threshold protocols, 64 pairs, runs 0..9: pairs with no run where exactly one attacks: {none}; such runs in all: {total}")
    print("    ", " | ".join(sample))

    pair = [{"name": "okA", "status": "verified", "ground": "his-own-resolve", "means": "general A is ready"},
            {"name": "okB", "status": "verified", "ground": "his-own-resolve", "means": "general B is ready"},
            {"name": "attA", "status": "defined", "ground": "okA & attB", "means": "A attacks: he is ready and B attacks"},
            {"name": "attB", "status": "defined", "ground": "okB & attA", "means": "B attacks: he is ready and A attacks"}]
    for claim in ("attA & attB", "attA <-> attB"):
        a = logic("G3", pair, claim)
        st = a.get("stipulation") or {}
        print(f"G3  the pair, {claim!r}: {a['disposition']} | passport: {a['passport']} | under each stipulation:",
              [(x.get('stipulation'), x.get('disposition')) for x in (st.get('answers') or [])])
    kinds = sorted({k for o in OUT for k in o.get("kinds", [])})
    print("G4  component kinds seen in the logic documents:", kinds)


# ---------------------------------------------------------------- the e-mail game
Q = "0.51 / (0.51 + 0.49*eps)"
Z_RAW, Z_CUT = "eps / (eps + (1 - eps)*eps)", "1 / (2 - eps)"


def eps_row(v):
    return [{"name": "eps", "value": v, "status": "verified", "ground": "the-rules", "means": "the chance that a message is lost"}]


def run_email():
    points, box = ("1/10", "1/100", "1/1000"), "[0.001,0.5]"
    e1 = f"2*({Q}) > -4*({Q}) + 2*(1 - ({Q}))"
    print("E1  Joanna with no message, A better than B:", {v: number("E1", eps_row(v), e1)["disposition"] for v in points + (box,)})
    for name, z in (("z = eps/(eps + (1-eps)*eps)", Z_RAW), ("z = 1/(2 - eps)", Z_CUT)):
        e2 = f"-4*({z}) + 2*(1 - ({z})) < 0"
        print(f"E2  the unanswered sender, B worse than A, {name}:", {v: number("E2", eps_row(v), e2)["disposition"] for v in points + (box,)})
        a = number("E3", eps_row("0"), e2)
        print(f"E3  the same at eps = 0, {name}:", a["disposition"], "|", (a.get("next") or a.get("refused") or a.get("log") or [""])[0])
    s = zsteps.check_chain(["x/(x + (1-x)*x) = 1/2", "1/(2-x) = 1/2"])
    OUT.append({"tag": "E3 zsteps", "result": json.loads(json.dumps(s, default=str))})
    print("E3  the algebra step that removes eps (zsteps; seen before the freeze):", json.dumps(s, default=str)[:260])
    # E4 as first laid (no rows, bare numbers) was REFUSED by the door: a document needs its rows. Laid again with the
    # two priors as rows - a correction of MY laying after the run, said here and in the MEASURED block.
    pri = [{"name": "p1", "value": "0.51", "status": "verified", "ground": "the-rules", "means": "the chance of state w1"},
           {"name": "p2", "value": "0.49", "status": "verified", "ground": "the-rules", "means": "the chance of state w2"}]
    bare = number("E4 first laying", [], "0.51*2 == 1.02")
    print("E4  first laying (no rows):", bare["disposition"], (bare.get("refused") or [""])[0])
    print("E4  p1*2 == 1.02:", number("E4", pri, "p1*2 == 1.02")["disposition"],
          "| p1*2 + p2*2 == 2:", number("E4", pri, "p1*2 + p2*2 == 2")["disposition"])
    e5 = f"-1*({Z_CUT}) + 2*(1 - ({Z_CUT})) < 0"
    print("E5  with the penalty -1 in place of -4:", {v: number("E5", eps_row(v), e5)["disposition"] for v in points})


if __name__ == "__main__":
    run_generals(); run_email()
    json.dump(OUT, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "generals.results.json"), "w"), indent=0, default=str)
    print("documents judged:", len(OUT))
