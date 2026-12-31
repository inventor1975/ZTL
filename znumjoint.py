# -*- coding: utf-8 -*-
"""
znumjoint — COMPARISONS THAT SHARE QUANTITIES, READ TOGETHER (draft 2026-12-17, Logic1; written with AI).

WHY (Logic2, 2026-12-13, the Penrose triangle; MEASURED again 2026-12-17 on ZTL db50e2c): the numeric floor reads every
comparison as an atom of its own. `(dA < dB) & (dB < dC) & (dC < dA)` over three verified boxes [0,10] is false for
EVERY value, yet each comparison alone is Z, the core sees three unrelated dirty atoms, and the claim comes out OPEN
with "it could still turn either way". The link through the shared quantities is lost when the claim is cut.

WHAT IS ADDED, and nothing else: among the 2^k ways the k open comparisons could fall, some CANNOT happen for any value
in the box. Such a way is struck out ONLY with a certificate the checker below accepts - nonnegative multipliers that
add the comparisons and the box's own bounds into a plain contradiction (Farkas; for strict signs: 0 < 0). The core then
judges the claim on every way that is left. If it gives ONE forced disposition on all of them, that is the claim's.
A way that is not struck out (not linear, no certificate found, a cap met) STAYS: the reading only ever loses
completions that are proved impossible, so it can turn OPEN into a forced verdict and never the other way round.

WHAT IT RESTS ON, said aloud: each quantity HAS one value inside its declared box (the row's own statement). So only
quantities that denote one thing with a value are read together: not `sample` (every occurrence is another measurement),
not `convention` (no value until one is declared), not a typed lattice (int, decimalK, fracM: a real-valued certificate
is still sound there - an empty real set has no lattice points - but the lattice may exclude MORE; left for later),
not a quantity without readings. The box's bounds enter as constraints, so a verdict that needs them rides their
provenance: the caller caps it at ON CREDIT exactly as for a single comparison.

TWO PARTS, kept apart: `find` SEARCHES for the multipliers (Fourier-Motzkin, exact fractions; nothing it says is
trusted), `check` VERIFIES them (a sum and a comparison of fractions). Only `check` decides.
"""
from fractions import Fraction
from itertools import product

MAX_JOINT = 6          # open comparisons read together (2^6 ways, each a small exact elimination)
MAX_ROWS = 4000        # rows an elimination may hold; past it the search gives up (the way STAYS)
MUTANT_CHECK = False   # TEST-ONLY sabotage: the checker accepts any multipliers
MUTANT_STRICT = False  # TEST-ONLY sabotage: a strict sign is read as a non-strict one by the search and the checker


def eligible(q):
    """a quantity that denotes ONE thing with a real value in its box"""
    return (isinstance(q, dict) and not q.get("sample") and not q.get("convention") and not q.get("discrete")
            and not q.get("no_readings"))


def linear(e, quantities, pinned=None):
    """(const, {name: coef}) when the expression is linear in its open quantities, else None.
    A quantity pinned to a point is its number; a product needs one constant side, a quotient a constant divisor.
    `pinned` (a set) collects the names so read: the number is the row's own bound, and a verdict that uses the
    comparison rides that bound's provenance like any other (Logic2's review, 2026-12-17; MEASURED before the fix:
    `(dB < dC) & (dC + 5 < dB + dA)` with dA=[5,5] on credit came out REFUTED outright, bearing_credit [])."""
    if isinstance(e, Fraction):
        return e, {}
    if isinstance(e, int) and not isinstance(e, bool):
        return Fraction(e), {}
    if isinstance(e, str):
        q = quantities.get(e)
        if not eligible(q):
            return None
        if q["lo"] == q["hi"] and isinstance(q["lo"], Fraction):
            if pinned is not None:
                pinned.add(e)
            return q["lo"], {}
        return Fraction(0), {e: Fraction(1)}
    if not isinstance(e, tuple) or not e:
        return None
    tag = e[0]
    if tag == "sum":
        c, co = Fraction(0), {}
        for a in e[1]:
            r = linear(a, quantities, pinned)
            if r is None:
                return None
            c += r[0]
            for k, v in r[1].items():
                co[k] = co.get(k, Fraction(0)) + v
        return c, {k: v for k, v in co.items() if v != 0}
    if tag in ("add", "sub") and len(e) == 3:
        a, b = linear(e[1], quantities, pinned), linear(e[2], quantities, pinned)
        if a is None or b is None:
            return None
        s = 1 if tag == "add" else -1
        co = dict(a[1])
        for k, v in b[1].items():
            co[k] = co.get(k, Fraction(0)) + s * v
        return a[0] + s * b[0], {k: v for k, v in co.items() if v != 0}
    if tag == "mul" and len(e) == 3:
        a, b = linear(e[1], quantities, pinned), linear(e[2], quantities, pinned)
        if a is None or b is None:
            return None
        if a[1] and b[1]:
            return None
        k, (c, co) = (a[0], b) if not a[1] else (b[0], a)
        return k * c, {n: k * v for n, v in co.items() if k * v != 0}
    if tag == "div" and len(e) == 3:
        a, b = linear(e[1], quantities, pinned), linear(e[2], quantities, pinned)
        if a is None or b is None or b[1] or b[0] == 0:
            return None
        return a[0] / b[0], {n: v / b[0] for n, v in a[1].items()}
    return None


def _row(c, co, strict):
    """the constraint  c + sum co[x]*x  < 0 (strict) or <= 0"""
    return (Fraction(c), {k: Fraction(v) for k, v in co.items() if v != 0}, bool(strict))


def atom_rows(kind, lin, value):
    """The ways a comparison `e1 KIND e2` (lin = e1 - e2) takes the truth value: a list of alternatives, each a list of rows.
    lt: T is d < 0, F is d >= 0;  le: T is d <= 0, F is d > 0;  eq: T is d <= 0 and -d <= 0, F is d < 0 OR d > 0."""
    c, co = lin
    neg = (-c, {k: -v for k, v in co.items()})
    if kind == "lt":
        return [[_row(c, co, True)]] if value else [[_row(neg[0], neg[1], False)]]
    if kind == "le":
        return [[_row(c, co, False)]] if value else [[_row(neg[0], neg[1], True)]]
    if kind == "eq":
        if value:
            return [[_row(c, co, False), _row(neg[0], neg[1], False)]]
        return [[_row(c, co, True)], [_row(neg[0], neg[1], True)]]
    return None


def box_rows(names, quantities):
    """the box's own bounds as rows, each with the quantity it belongs to: [(row, name)]"""
    out = []
    for n in sorted(names):
        q = quantities[n]
        if isinstance(q["hi"], Fraction):
            out.append((_row(-q["hi"], {n: 1}, False), n))          # x - hi <= 0
        if isinstance(q["lo"], Fraction):
            out.append((_row(q["lo"], {n: -1}, False), n))          # lo - x <= 0
    return out


def check(rows, ys):
    """THE CHECKER. rows: [(const, {x: coef}, strict)], ys: one multiplier a row. True only when the multipliers are
    >= 0, every quantity cancels, and what is left is a contradiction: the sum of constants K > 0 (every row says
    its side <= 0), or K == 0 with a strict row among those used (0 < 0)."""
    if MUTANT_CHECK:
        return True
    if len(ys) != len(rows) or any(not isinstance(y, Fraction) or y < 0 for y in ys):
        return False
    K, co, strict = Fraction(0), {}, False
    for (c, r, s), y in zip(rows, ys):
        if y == 0:
            continue
        K += y * c
        strict = strict or (s and not MUTANT_STRICT)
        for x, v in r.items():
            co[x] = co.get(x, Fraction(0)) + y * v
    if any(v != 0 for v in co.values()):
        return False
    return K > 0 or (K == 0 and strict)


def find(rows):
    """THE SEARCH (not trusted): multipliers for `check`, or None. Fourier-Motzkin, each derived row carrying the
    combination of the given rows it is."""
    work = [(c, dict(r), s and not MUTANT_STRICT, {i: Fraction(1)}) for i, (c, r, s) in enumerate(rows)]
    names = sorted({x for _, r, _, _ in work for x in r})
    def done(w):
        for c, r, s, comb in w:
            if not r and (c > 0 or (c == 0 and s)):
                return [comb.get(i, Fraction(0)) for i in range(len(rows))]
        return None
    for x in names:
        got = done(work)
        if got:
            return got
        pos = [t for t in work if t[1].get(x, 0) > 0]
        neg = [t for t in work if t[1].get(x, 0) < 0]
        rest = [t for t in work if not t[1].get(x, 0)]
        if len(rest) + len(pos) * len(neg) > MAX_ROWS:
            return None
        for cp, rp, sp, kp in pos:
            for cn, rn, sn, kn in neg:
                a, b = Fraction(1) / rp[x], Fraction(1) / -rn[x]
                r = {}
                for k in set(rp) | set(rn):
                    v = a * rp.get(k, 0) + b * rn.get(k, 0)
                    if v != 0 and k != x:
                        r[k] = v
                comb = {}
                for k, v in kp.items():
                    comb[k] = comb.get(k, Fraction(0)) + a * v
                for k, v in kn.items():
                    comb[k] = comb.get(k, Fraction(0)) + b * v
                rest.append((a * cp + b * cn, r, sp or sn, comb))
        work = rest
    return done(work)


def impossible(rows):
    """multipliers the checker accepts, or None"""
    ys = find(rows)
    return ys if ys is not None and check(rows, ys) else None


def joint(natoms, quantities, marking, judge_with):
    """READ THE OPEN COMPARISONS TOGETHER.
    natoms: {name: (kind, e1, e2, text)}; marking: {atom: T/F/Z}; judge_with(extra_marking) -> the core's disposition.
    -> None when nothing is gained, else {"disposition", "atoms", "struck": [...], "left": [...], "bounds_used": [...]}.
    Only FORCED dispositions are returned, and only when every way that is left gives the same one."""
    lins, pins = {}, {}
    for n, (kind, e1, e2, _text) in natoms.items():
        if marking.get(n) != "Z" or kind not in ("lt", "le", "eq"):
            continue
        pins[n] = set()
        a, b = linear(e1, quantities, pins[n]), linear(e2, quantities, pins[n])
        if a is None or b is None:
            continue
        co = dict(a[1])
        for k, v in b[1].items():
            co[k] = co.get(k, Fraction(0)) - v
        co = {k: v for k, v in co.items() if v != 0}
        if co:
            lins[n] = (kind, (a[0] - b[0], co))
    # only comparisons that share a quantity with another one (alone, a comparison is what the floor already read)
    names = sorted(n for n in lins if any(m != n and set(lins[m][1][1]) & set(lins[n][1][1]) for m in lins))
    if len(names) < 2 or len(names) > MAX_JOINT:
        return None
    used = sorted({x for n in names for x in lins[n][1][1]})
    box = box_rows(used, quantities)
    struck, left, bounds_used = [], [], set()
    for values in product((True, False), repeat=len(names)):
        alts = [atom_rows(lins[n][0], lins[n][1], v) for n, v in zip(names, values)]
        certs, all_out, rides = [], True, set()
        for pick in product(*alts):                       # every alternative of the way must be impossible
            owner = [n for n, part in zip(names, pick) for _ in part]     # the comparison each row came from
            rows = [r for part in pick for r in part] + [r for r, _ in box]
            ys = impossible(rows)
            if ys is None:
                all_out = False
                break
            nb = len(rows) - len(box)
            certs.append({"rows": [_show(r) for r in rows], "multipliers": [str(y) for y in ys]})
            rides |= {box[i][1] for i in range(len(box)) if ys[nb + i] != 0}
            # a comparison the certificate used carries the pinned quantities read as numbers inside it
            rides |= {q for i in range(nb) if ys[i] != 0 for q in pins[owner[i]]}
        way = {n: ("T" if v else "F") for n, v in zip(names, values)}
        if all_out:
            bounds_used |= rides                          # only a way that IS struck out lends its bounds
        (struck if all_out else left).append({"way": way, "certificates": certs} if all_out else way)
    if not struck:
        return None
    if not left:
        # every way struck out: for a non-empty box one way is always the true one, so this is a broken box or a
        # broken checker. No verdict is drawn from it; it is SAID, not passed over in silence (Logic2's review).
        return {"disposition": None, "atoms": names, "quantities": used,
                "note": "every way the comparisons could fall was struck out: the box is contradictory; nothing is concluded"}
    disps = {judge_with(w) for w in left}
    if len(disps) != 1:
        return None
    d = disps.pop()
    if d not in ("EARNED", "REFUTED", "UNEARNED, CLASSICALLY TRUE", "UNEARNED, CLASSICALLY FALSE"):
        return None
    return {"disposition": d, "atoms": names, "struck": struck, "left": left, "bounds_used": sorted(bounds_used),
            "quantities": used}


def _show(row):
    c, r, s = row
    body = " + ".join(f"{v}*{k}" for k, v in sorted(r.items())) or "0"
    return f"{body} + {c} {'<' if s else '<='} 0"
