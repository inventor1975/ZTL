# -*- coding: utf-8 -*-
"""zlrat — the LRAT checker of lean/ZLrat.lean, line for line in Python (2026-11-30).

WHY. `ZLrat.check_sound` (zero axioms) proves: if `check (index 1 f) ps` accepts, no assignment satisfies f. The kernel
runs that check on a certificate in seconds per hundred lines (W(3,5): 130 lines, ~9 s) — too slow for a judge that
answers on every request. This file is the same function on the same data, so a certificate it accepts is one the
kernel would accept; `test_zcdcl.py` hands small certificates to the kernel too (through lrat/lrat2lean.py) and
compares. What is proved is the Lean function; that this file computes the same function is CHECKED (by that test and
by construction: one Python function per Lean definition, same names), not proved.

DATA, as in Lean: a literal is (v, neg) with v >= 1; a clause is a list of literals; the database maps an id to a
clause (the newest clause under an id wins, as `look` finds the head of the list first); a step is
("add", id, clause, hints) or ("del", ids). Integers in the DIMACS sense (v or -v) are accepted at the edges.
"""


def lit(x):
    """DIMACS integer -> (v, neg)."""
    return (abs(x), x < 0)


def nlit(l):
    return (l[0], not l[1])


def is_f(A, l):
    """`isF`: l is false under the partial assignment A (a set of literals taken as true)."""
    return nlit(l) in A


def unk(A, c):
    """`unk`: the literals of c not yet false under A, in order."""
    return [l for l in c if not is_f(A, l)]


def negs(c):
    return [nlit(l) for l in c]


def rup(db, A, hints):
    """`rup`: unit propagation along the hints; True iff the last hint clause becomes empty."""
    A = set(A)
    for h in hints:
        D = db.get(h)
        if D is None:
            return False
        u = unk(A, D)
        if not u:
            return True
        if len(u) > 1:
            return False
        A.add(u[0])
    return False


def check(db, steps):
    """`check`: accept iff every added clause is RUP and some added clause is empty (the first empty one ends it)."""
    db = dict(db)
    for st in steps:
        if st[0] == "add":
            _, i, c, hs = st
            if not rup(db, negs(c), hs):
                return False
            if not c:
                return True
            db[i] = list(c)
        else:
            for i in st[1]:
                db.pop(i, None)
    return False


def index(f, start=1):
    """`index 1 f`: the formula's clauses numbered from 1."""
    return {start + k: list(c) for k, c in enumerate(f)}


def check_formula(f, steps):
    """f: list of clauses of DIMACS integers or (v, neg) literals; steps: as above, clauses likewise."""
    norm = lambda c: [lit(x) if isinstance(x, int) else x for x in c]
    return check(index([norm(c) for c in f]),
                 [("add", s[1], norm(s[2]), list(s[3])) if s[0] == "add" else ("del", list(s[1])) for s in steps])


def to_text(steps):
    """The certificate in LRAT text (what lrat/lrat2lean.py reads)."""
    out, last = [], 0
    for s in steps:
        if s[0] == "add":
            last = s[1]
            lits = [(-v if neg else v) for v, neg in (lit(x) if isinstance(x, int) else x for x in s[2])]
            out.append(" ".join(map(str, [s[1]] + lits + [0] + list(s[3]) + [0])))
        else:
            out.append(" ".join(map(str, [last, "d"] + list(s[1]) + [0])))
    return "\n".join(out) + "\n"
