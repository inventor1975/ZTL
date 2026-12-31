# -*- coding: utf-8 -*-
"""
znumsolve — the judge learns to narrow: a solver that issues receipts.

Stage 2 of the plan settled in words with the curator. Until now the
numeric floor computed FORWARDS: given the quantities, judge the claim.
That made it a checker and not a solver — "x + x == 10" came back OPEN
with the cure "measure x", which is true and useless, since the sheet
already says everything needed to pin x.

Backward narrowing closes that. Each comparison is read as a CONSTRAINT
and pushed back onto the quantities it mentions; the pass repeats to a
fixed point. The rule per variable is hull consistency: drop exactly
those values of x for which NO choice of the other quantities inside
their own boxes satisfies the constraint. That is sound by construction —
a value is removed only when it is refuted whatever the others do — and
section 3 measures it anyway, on an exhaustive grid, because "sound by
construction" is the kind of sentence this project does not accept from
others.

Two properties make this ours rather than a small interval solver:

  * the TYPE does the last mile. x + x == 10 over the rationals gives
    x = 5 outright; k == 8/3 with k an integer gives the EMPTY box, which
    is a refutation and not a failure to converge. The lattice is what
    turns narrowing into an answer.
  * the answer carries its RECEIPT. A pinned value inherits the
    provenance of every bound that pinned it, so the solver says not just
    "x = 5" but "x = 5, ON CREDIT, because line3's bound is undocumented"
    — with the cure attached.

Honest boundaries, stated before the examples: propagation runs over
CONJUNCTIONS of comparisons only (a disjunction constrains nothing on its
own); it is exact on the linear fragment and silently skipped outside it,
never guessed; `sample` quantities are not narrowed at all, since each
occurrence is a separate act and the constraint speaks about occurrences,
not about the name; and an interval solver returns a BOX, so a
non-degenerate answer is the normal case, not a bug.

Run:  python3 znumsolve.py
"""
import os
import re
import sys
from fractions import Fraction

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, _HERE)

from znum import _mlin, _ev_mlin, _ev                              # noqa: E402
from znum import (INF, EARNED, CREDIT, qty, num, fmt, _linear,   # noqa: E402
                  _NotLinear, _step, typename, _poly, _rat_sqrt, _NoReadings,
                  QSqrt, qsqrt_of, _ev_exact, names_in as _names_in,
                  _upoly, _ptrim, _pdivmod, _real_roots)
from znum import (_padd as _upadd, _pmul as _upmul, _peval as _upeval,     # noqa: E402
                  _pderiv as _upderiv, _peval_iv as _upeval_iv, _iv_div)
from znumjudge import (parse_quantities, extract_comparisons,     # noqa: E402
                       judge_sheet_claim, _closes_last)

MAX_ROUNDS = 32


def _hull(kind, form_c, terms, name, quantities):
    """The values of `name` that survive the constraint, given the others.

    `form_c + Σ k·x  ⋈  0` with ⋈ from the comparison. Isolate the
    variable, evaluate the rest over its current box, and keep exactly the
    values for which SOME choice of the rest satisfies the constraint.

    PROVED (2026-11-27, lean/ZHull.lean, zero axioms): sound for le/eq, and exact for le (the sign-picked corner
    satisfies it); the bounds this function returns are the kernel's (inventory/zhull_lean_bridge.py, 300 cases).
    Not proved: the strict `lt` side and the division by k (exact Fraction arithmetic, run)."""
    k = sum(coef for key, (coef, nm) in terms.items() if nm == name)
    if k == 0:
        return None
    rlo = rhi = form_c
    for key, (coef, nm) in terms.items():
        if nm == name:
            continue
        q = quantities[nm]
        ends = (coef * q["lo"], coef * q["hi"])
        rlo, rhi = rlo + min(ends), rhi + max(ends)
    # k·x ⋈ -rest, with rest ranging over [rlo, rhi]
    strict_lo = strict_hi = False
    if kind == "eq":
        lo, hi = -rhi, -rlo
    elif kind == "le":
        lo, hi = -INF, -rlo
    else:                                    # lt: the upper bound is STRICT
        lo, hi = -INF, -rlo
        strict_hi = True
    if k < 0:
        lo, hi = (-hi if hi != INF else -INF), (-lo if lo != -INF else INF)
        strict_lo, strict_hi = strict_hi, strict_lo
        k = -k
    lo = lo if lo == -INF else lo / k
    hi = hi if hi == INF else hi / k
    return lo, hi, strict_lo, strict_hi


def _exact_roots(p, q, c):
    """The exact roots of q·x² + p·x + c = 0 (a line when q = 0): Fractions,
    or QSqrt (p0 + q0·√d) when the discriminant is not a rational square."""
    if q == 0:
        return [-c / p] if p != 0 else []
    d = p * p - 4 * q * c
    if d < 0:
        return []
    r = qsqrt_of(d) if d > 0 else Fraction(0)
    return [(-p - r) / (2 * q) if not isinstance(r, QSqrt) else (-r - p) / (2 * q),
            (-p + r) / (2 * q) if not isinstance(r, QSqrt) else (r - p) / (2 * q)]


def _parabola_pieces(kind, p, q, c, box):
    """The parts of `box` where  q·x² + p·x + c ⋈ 0  can hold, from the
    discriminant (a line, q = 0, is taken for `eq` too). Roots are enclosed by
    the square root's rational clamp, exact when D is a rational square; each
    piece is a SUPERSET of the true solutions in it (strictness is not used to
    tighten), so narrowing to the pieces is sound, and none is a refutation."""
    if q == 0:
        if kind != "eq" or p == 0:
            return None
        r = -c / p
        sets = [(r, r)]
    else:
        d = p * p - 4 * q * c
        roots = []
        if d >= 0:
            s_lo, s_hi = _rat_sqrt(d)
            for sg in (-1, 1):
                ends = ((-p + sg * s_lo) / (2 * q), (-p + sg * s_hi) / (2 * q))
                roots.append((min(ends), max(ends)))
            roots.sort()
            if d == 0:
                roots = roots[:1]
        if kind == "eq":
            sets = roots
        elif q > 0:                  # q·x² + p·x + c <= 0 between the roots
            sets = [(roots[0][0], roots[-1][1])] if roots else []
        else:                        # ... and outside them when q < 0
            sets = ([(-INF, roots[0][1]), (roots[1][0], INF)] if len(roots) == 2
                    else [(-INF, INF)])
    pieces = []
    for lo, hi in sets:
        lo, hi = max(lo, box["lo"]), min(hi, box["hi"])
        if lo <= hi:
            pieces.append((lo, hi))
    return pieces


def _quadratic(kind, e1, e2, qs):
    """ONE unknown under a quadratic constraint: the parts of its box that
    can satisfy  q·x² + p·x + c ⋈ 0, found from the discriminant.

    The curator's X*X-2X+5=0 (2026-09-24): D = p² - 4qc < 0 means no real x
    makes the equation true, which is a refutation, not a stall; D = 0 gives
    one root, D > 0 two, and both are kept («корня-то два»). Returns
    (name, pieces, seen) or None when the constraint is not one parabola in
    one non-sample unknown."""
    seen = set()
    try:
        c, terms, _, _ = _poly(("sub", e1, e2), qs, [0], seen)
    except (_NotLinear, KeyError, _NoReadings):
        return None
    live = [(k, t) for k, t in terms.items() if t[0] != 0 or t[1] != 0]
    if len(live) != 1:
        return None
    key, (p, q, name) = live[0]
    if q == 0 or key != name:
        return None                  # linear (the linear rule's), or a sample
    return (name, _parabola_pieces(kind, p, q, c, qs[name]), seen,
            _exact_roots(p, q, c) if kind == "eq" else [])


def _exact_eq(kind, e1, e2, qs):
    """`name == E` where E computes EXACTLY from pinned quantities and solved
    roots (a Fraction, or p + q·√d): the name is that value. MEASURED
    2026-09-24: r == sqrt(2) stayed OPEN, and so did a model's table once its
    discriminant was not a square (sqrtD == sqrt(disc) unread, x1 a box).
    Returns (name, pieces, seen, exact) or None."""
    if kind != "eq":
        return None
    for side, other in ((e1, e2), (e2, e1)):
        if not isinstance(side, str) or side not in qs:
            continue
        q = qs[side]
        if q.get("sample") or q.get("exact") is not None or \
                (q["lo"] == q["hi"] and not isinstance(q["lo"], float)):
            continue
        try:
            v = _ev_exact(other, qs)
        except (_NotLinear, KeyError, ZeroDivisionError):
            continue
        seen = {n for n in _names_in(other) if n in qs}
        if side in seen:
            continue
        if isinstance(v, QSqrt):
            inside = ((q["lo"] == -INF or (v - q["lo"]).sign() >= 0) and
                      (q["hi"] == INF or (q["hi"] - v).sign() >= 0))
            lo, hi = v.enclose()
            pieces = [(max(lo, q["lo"]), min(hi, q["hi"]))] if inside else []
        else:
            pieces = [(v, v)] if q["lo"] <= v <= q["hi"] else []
        return side, pieces, seen, [v]
    return None


def _upoly_roots(kind, e1, e2, qs):
    """ONE unknown under an equation of degree >= 3: its real roots in its box,
    isolated by Sturm (znum._real_roots) — a rational root exact, an irrational
    one clamped. Rational roots are divided out; when a quadratic factor is left,
    its roots are held exactly (p + q·√d). No root in the box is a refutation.
    Returns (name, pieces, seen, exact) or None."""
    if kind != "eq":
        return None
    seen = set()
    try:
        coeffs, name = _upoly(("sub", e1, e2), qs, seen)
    except (_NotLinear, KeyError, _NoReadings):
        return None
    coeffs = _ptrim(coeffs)
    if name is None or len(coeffs) <= 3 or qs[name].get("sample"):
        return None
    box = qs[name]
    pieces = _real_roots(coeffs, box["lo"], box["hi"])
    rest = coeffs
    for l, h in pieces:
        if l == h:
            rest = _pdivmod(rest, [-l, Fraction(1)])[0]
    exact = []
    rest = _ptrim(rest)
    if len(rest) == 3:
        c, p, q = rest
        exact = _exact_roots(p, q, c)
    return name, pieces, seen, exact


# ------------------------- linear systems with parameters in the coefficients
# MATRIX-DESIGN.md (2026-10-09). The rows of the claim's equalities are read as
# A(p) x = b(p): x the unknowns ('?'), p the PARAMETERS — quantities with a finite
# box that are not pinned. Exact when every parameter sits in one rank-one block
# (then each unknown is linear-fractional in each parameter, and its range over
# the box is the hull of the corner solutions); otherwise nothing is narrowed and
# the log says why. A sheet with no parameter in a coefficient never comes here
# with anything to do: `_solve_linear_system` has already pinned what it can.
PARAM_MAX_KEYS = 10      # 2**10 corners; the multilinear floor's cap, the studio's atom cap


def _pmul(a, b):
    """Product of two polynomials {monomial: coef}; a monomial is a sorted
    tuple of parameter names, repeats allowed (a minor may square a name)."""
    out = {}
    for m1, k1 in a.items():
        for m2, k2 in b.items():
            m = tuple(sorted(m1 + m2))
            out[m] = out.get(m, Fraction(0)) + k1 * k2
    return {m: k for m, k in out.items() if k != 0}


def _psub(a, b):
    out = dict(a)
    for m, k in b.items():
        out[m] = out.get(m, Fraction(0)) - k
    return {m: k for m, k in out.items() if k != 0}


def _peval(p, at):
    s = Fraction(0)
    for m, k in p.items():
        t = k
        for name in m:
            t *= at[name]
        s += t
    return s


def _rank_one_in(param, A, b, rows, unknowns):
    """True iff [dA/dparam | db/dparam] has rank <= 1 IDENTICALLY in the other
    parameters: every 2x2 minor vanishes as a polynomial (never sampled)."""
    def deriv(poly):
        return {tuple(n for n in m if n != param): k for m, k in poly.items()
                if param in m}
    cols = list(unknowns) + ["_rhs"]
    M = {}
    for r in rows:
        for c in cols:
            src = b.get(r, {}) if c == "_rhs" else A.get((r, c), {})
            d = deriv(src)
            if d:
                M[(r, c)] = d
    ent = list(M)
    for i in range(len(ent)):
        r1, c1 = ent[i]
        for j in range(i + 1, len(ent)):
            r2, c2 = ent[j]
            if r1 == r2 or c1 == c2:
                continue
            minor = _psub(_pmul(M[(r1, c1)], M[(r2, c2)]),
                          _pmul(M.get((r1, c2), {}), M.get((r2, c1), {})))
            if minor:
                return False
    return True


def _axpy(row_i, f, row_p):
    """row_i - f * row_p, an entry left AS IS where row_p has 0 (a - f*0 = a exactly: the same numbers, fewer
    Fraction operations). MEASURED 2026-11-09: a 128-link chain's system — bidiagonal, its pivot rows almost all 0 —
    spent most of ZTL's 3.1 s on products with 0."""
    return [a - f * b if b else a for a, b in zip(row_i, row_p)]


def _solve_exact(Ab, n):
    """Gaussian elimination over Fractions on an n x n system given as rows
    [a_1..a_n, b]. Returns (x, det) or (None, 0) if singular."""
    M = [list(r) for r in Ab]
    det = Fraction(1)
    for c in range(n):
        piv = next((i for i in range(c, n) if M[i][c] != 0), None)
        if piv is None:
            return None, Fraction(0)
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            det = -det
        det *= M[c][c]
        inv = 1 / M[c][c]
        for i in range(n):
            if i != c and M[i][c] != 0:
                f = M[i][c] * inv
                M[i] = _axpy(M[i], f, M[c])
    return [M[i][n] / M[i][i] for i in range(n)], det


def _solve_exact_multi(M, n):
    """Gauss-Jordan over Fractions on n x n rows [a_1..a_n, b_1..b_k] (several right-hand sides at once).
    Returns (columns: k lists of n values, det), or (None, 0) if singular."""
    M = [list(r) for r in M]
    det = Fraction(1)
    for c in range(n):
        piv = next((i for i in range(c, n) if M[i][c] != 0), None)
        if piv is None:
            return None, Fraction(0)
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            det = -det
        det *= M[c][c]
        inv = 1 / M[c][c]
        for i in range(n):
            if i != c and M[i][c] != 0:
                f = M[i][c] * inv
                M[i] = _axpy(M[i], f, M[c])
    k = len(M[0]) - n
    return [[M[i][n + j] / M[i][i] for i in range(n)] for j in range(k)], det


def affine_range(c0, coef, box):
    """The exact range of c0 + sum_p coef[p] * p over a box {p: (lo, hi)}: each term at its own end, chosen by the
    sign of its coefficient (lean/ZSuperpose.lean, `affine_low_le` / `affine_high_ge` / `affine_attained`)."""
    lo = hi = Fraction(c0)
    for p, c in coef.items():
        a, b = box[p]
        lo += c * (a if c >= 0 else b)
        hi += c * (b if c >= 0 else a)
    return lo, hi


def _superpose(A, b, ridx, unknowns, params):
    """PARAMETERS ONLY ON THE RIGHT-HAND SIDE, the right-hand side AFFINE in them (2026-10-20, the bridge girder:
    a constant 141 x 141 truss matrix, 11 toleranced loads — over the corner cap of 10, so the floor refused and the
    stand certified 90 unknowns one by one, minutes each). A x = b0 + sum_p b_p p with A constant gives, by linearity,
    x = A^-1 b0 + sum_p (A^-1 b_p) p EXACTLY: one elimination with 1 + |params| right-hand sides instead of 2^|params|
    solutions. -> ({unknown: (c0, {p: c})}, None) or (None, reason)."""
    n = len(unknowns)
    full = {i: [_peval(A.get((i, u), {}), {}) for u in unknowns]
            + [b[i].get((), Fraction(0))] + [b[i].get((p,), Fraction(0)) for p in params] for i in ridx}
    # independent rows of the constant matrix; an OVERDETERMINED system (more rows than unknowns — a quantity fixed
    # earlier leaves a redundant equality, 2026-10-20) is kept only if every extra row holds for EVERY value of the
    # parameters: its residual, affine in them, must vanish identically (each coefficient exactly 0)
    chosen, basis = [], []
    for i in ridx:
        v = full[i][:n]
        for (pc_, bv) in basis:
            if v[pc_] != 0:
                f = v[pc_] / bv[pc_]
                v = [x - f * y for x, y in zip(v, bv)]
        nz = next((c for c, x in enumerate(v) if x != 0), None)
        if nz is not None:
            basis.append((nz, v))
            chosen.append(i)
    if len(chosen) < n:
        return None, None
    cols, det = _solve_exact_multi([full[i] for i in chosen], n)
    if cols is None or det == 0:
        return None, "singular: the constant matrix of the system has no inverse"
    for i in ridx:
        if i in chosen:
            continue
        row = full[i]
        for k in range(1 + len(params)):            # residual's constant and each parameter's coefficient
            if sum((row[j] * cols[k][j] for j in range(n)), Fraction(0)) != row[n + k]:
                return None, ("overdetermined: an equality beyond the independent ones does not hold for every "
                              "value of the parameters")
    return {u: (cols[0][j], {p: cols[1 + k][j] for k, p in enumerate(params) if cols[1 + k][j] != 0})
            for j, u in enumerate(unknowns)}, None


def _param_corners(qs, atoms, rhs_only_ok=False, is_unknown=None, one_rank_many=False):
    """Read the committed equalities as A(p) x = b(p) and solve them at every
    corner of the parameters' box. Returns a dict: unknowns, params, in_A,
    rows (the chunks used), corners [(at, solution)], contributors, skipped
    (names in equalities left out), reason (None when solved).

    one_rank_many: when exactly ONE parameter enters with rank > 1 and every
    other with rank one, do not refuse — return the system with "rank_many"
    set to that parameter and no corners (its extremes may lie inside the box;
    `_solve_rank_many` finds them). Callers that READ the corners (the
    dependence reading) leave the flag off and keep the refusal."""
    if is_unknown is None:
        def is_unknown(q):
            return isinstance(q["lo"], float) or isinstance(q["hi"], float)
    out = {"unknowns": [], "params": [], "in_A": set(), "rows": [], "corners": [],
           "contributors": set(), "skipped": [], "reason": None}
    rows = []                     # (A_row {unknown: poly}, b_row poly, chunk)
    for kind, e1, e2, chunk in atoms.values():
        if kind != "eq":
            continue
        keys, seen = {}, set()
        try:
            terms, _ = _mlin(("sub", e1, e2), qs, [0], keys, seen)
        except (_NotLinear, _NoReadings, KeyError):
            out["skipped"].append(_names_in(e1) | _names_in(e2))
            continue
        if any(qs[nm].get("sample") for nm in keys.values()):
            continue
        a_row, const, ok = {}, {}, True
        for mono, coef in terms.items():
            if coef == 0:
                continue
            names = [keys[k] for k in mono]
            unk = [nm for nm in names if is_unknown(qs[nm])]
            if len(unk) > 1:
                ok = False                # unknown times unknown: not linear
                break
            par = tuple(sorted(nm for nm in names if nm not in unk))
            if unk:
                poly = a_row.setdefault(unk[0], {})
                poly[par] = poly.get(par, Fraction(0)) + coef
            else:
                const[par] = const.get(par, Fraction(0)) - coef
        if ok and a_row:
            rows.append((a_row, {m: k for m, k in const.items() if k != 0}, chunk))
            out["contributors"] |= seen
        elif not ok:
            out["skipped"].append(set(keys.values()))
    if not rows:
        out["reason"] = ""
        return out
    params = sorted({nm for a_row, b_row, _ in rows
                     for poly in list(a_row.values()) + [b_row]
                     for m in poly for nm in m})
    in_A = {nm for a_row, _, _ in rows for poly in a_row.values() for m in poly for nm in m}
    out.update(params=params, in_A=in_A, rows=[c for _, _, c in rows])
    if not params or (not in_A and not rhs_only_ok):
        # no parameter at all: _solve_linear_system's job; parameters only on the
        # right-hand side: the existing hull narrowing reads them, and that path is
        # kept word for word — nothing changes where the floor already worked
        out["reason"] = ""
        return out
    if any(isinstance(qs[p]["lo"], float) or isinstance(qs[p]["hi"], float) for p in params):
        out["reason"] = "a coefficient rests on an unbounded quantity: not solved as a system"
        return out
    # A quantity known EXACTLY (lo == hi: a catalogue value of the chosen design, a given constant) is a number, not a
    # parameter: it may sit in the matrix (2026-10-20, the bridge girder: the stress laws s == N / BOT.A put the chosen
    # section in A, and the system was refused as "11 parameters > 10" though only the 11 loads vary).
    point = {p: qs[p]["lo"] for p in params if qs[p]["lo"] == qs[p]["hi"]}
    wide = [p for p in params if p not in point]
    if wide and not (in_A - set(point)) and all(
            sum(1 for nm in m if nm not in point) <= 1 for _, b_row, _ in rows for m in b_row):
        # SUPERPOSITION: no varying parameter in A, the right-hand side affine in them — exact for ANY number
        unknowns_s = sorted({u for a_row, _, _ in rows for u in a_row})
        A_s = {(i, u): {(): _peval(poly, point)} for i, (a_row, _, _) in enumerate(rows) for u, poly in a_row.items()}
        b_s = {}
        for i, (_, b_row, _) in enumerate(rows):
            acc = {}
            for m, coef in b_row.items():
                w = [nm for nm in m if nm not in point]
                val = coef
                for nm in m:
                    if nm in point:
                        val *= point[nm]
                key = (w[0],) if w else ()
                acc[key] = acc.get(key, Fraction(0)) + val
            b_s[i] = acc
        aff, why = _superpose(A_s, b_s, list(range(len(rows))), unknowns_s, wide)
        if aff is not None:
            out.update(unknowns=unknowns_s, affine=aff, params=wide)
            return out
        if why:
            out["reason"] = why
            return out
    if len(params) > PARAM_MAX_KEYS:
        out["reason"] = (f"{len(params)} parameters in the coefficients, "
                         f"cap {PARAM_MAX_KEYS}: not solved as a system")
        return out
    unknowns = sorted({u for a_row, _, _ in rows for u in a_row})
    out["unknowns"] = unknowns
    A = {(i, u): poly for i, (a_row, _, _) in enumerate(rows) for u, poly in a_row.items()}
    b = {i: b_row for i, (_, b_row, _) in enumerate(rows)}
    ridx = list(range(len(rows)))
    bad = [p for p in params if not _rank_one_in(p, A, b, ridx, unknowns)]
    if bad and not (one_rank_many and len(bad) == 1):
        out["reason"] = (f"parameter {bad[0]} enters the coefficients with rank > 1: "
                         f"the corners are not exact, not solved as a system"
                         + (f" (and {len(bad) - 1} more)" if len(bad) > 1 else ""))
        return out
    # independent rows at the midpoint (exact); the system must be square
    mid = {p: (qs[p]["lo"] + qs[p]["hi"]) / 2 for p in params}
    n = len(unknowns)
    chosen, basis = [], []
    for i in ridx:
        v = [_peval(A.get((i, u), {}), mid) for u in unknowns]
        for (piv_col, bv) in basis:
            if v[piv_col] != 0:
                f = v[piv_col] / bv[piv_col]
                v = [x - f * y for x, y in zip(v, bv)]
        nz = next((c for c, x in enumerate(v) if x != 0), None)
        if nz is not None:
            basis.append((nz, v))
            chosen.append(i)
    if len(chosen) < n:
        out["reason"] = (f"{len(chosen)} independent equalities for {n} unknowns "
                         f"at the box's midpoint: not uniquely solvable")
        return out
    if len(chosen) < len(ridx):
        # an equality beyond the independent ones holding at every CORNER does not
        # make it hold INSIDE the box (its residual need not be multiaffine), and a
        # reading where it fails has no solution at all — refuse, do not guess
        out["reason"] = (f"{len(rows)} equalities for {n} unknowns: overdetermined, "
                         f"not solved as a system")
        return out
    if bad:
        out["rank_many"] = bad[0]
        out["system"] = (A, b, chosen, unknowns, params)
        return out
    sign = None
    corners = [[]]
    for p in params:
        corners = [c + [e] for c in corners for e in (qs[p]["lo"], qs[p]["hi"])]
    for corner in corners:
        at = dict(zip(params, corner))
        Ab = [[_peval(A.get((i, u), {}), at) for u in unknowns] + [_peval(b[i], at)]
              for i in chosen]
        x, det = _solve_exact(Ab, n)
        if x is None or det == 0:
            out["reason"] = "singular at a corner of the box: not solved as a system"
            return out
        s = det > 0
        if sign is None:
            sign = s
        elif s != sign:
            out["reason"] = ("the determinant changes sign over the box: "
                             "not solved as a system")
            return out
        out["corners"].append((at, dict(zip(unknowns, x))))
    return out


def _udet(M):
    """Determinant of a square matrix of univariate polynomials (coefficient
    lists, degree 0 first) by fraction-free Bareiss elimination: every division
    is exact, so the result is the exact determinant polynomial."""
    n = len(M)
    M = [[list(c) for c in row] for row in M]
    sign, prev = 1, [Fraction(1)]
    for k in range(n - 1):
        if not any(M[k][k]):
            sw = next((i for i in range(k + 1, n) if any(M[i][k])), None)
            if sw is None:
                return [Fraction(0)]
            M[k], M[sw] = M[sw], M[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num_ = _upadd(_upmul(M[k][k], M[i][j]), _upmul(M[i][k], M[k][j]), -1)
                q, r = _pdivmod(num_, prev)
                if any(r):
                    raise ArithmeticError("Bareiss: inexact division")
                M[i][j] = q
        prev = M[k][k]
    det = M[n - 1][n - 1]
    return [sign * c for c in det]


def _solve_rank_many(pc, qs):
    """One parameter p of rank > 1 (one steel batch for three bars), every other
    parameter rank one. For each corner of the OTHERS (monotone there: rank one,
    linear-fractional), every unknown is x_i(p) = N_i(p)/D(p) by Cramer, both
    polynomials EXACT (`_udet`). D must keep its sign on p's interval at every
    corner (no singular reading inside the box). The extremes of x_i on the
    interval sit at its ends or at the real roots of N_i' D - N_i D' (Sturm,
    `_real_roots`): a rational root is evaluated exactly; an irrational one is
    clamped to 1e-12 and enclosed by interval Horner — sound, then not exact.
    Returns (ranges, exact, reason)."""
    A, b, chosen, unknowns, params = pc["system"]
    p = pc["rank_many"]
    plo, phi = qs[p]["lo"], qs[p]["hi"]
    others = [q for q in params if q != p]
    corners = [[]]
    for q in others:
        corners = [c + [e] for c in corners for e in (qs[q]["lo"], qs[q]["hi"])]

    def upoly(poly, at):          # multivariate {monomial: coef} -> univariate in p
        out = [Fraction(0), Fraction(0)]
        for m, k in poly.items():
            t, deg = k, 0
            for nm in m:
                if nm == p:
                    deg += 1
                else:
                    t *= at[nm]
            while len(out) <= deg:
                out.append(Fraction(0))
            out[deg] += t
        return _ptrim(out)

    n = len(unknowns)
    lo, hi, exact, sign = {}, {}, True, None
    for corner in corners:
        at = dict(zip(others, corner))
        Mx = [[upoly(A.get((i, u), {}), at) for u in unknowns] for i in chosen]
        bv = [upoly(b[i], at) for i in chosen]
        D = _udet(Mx)
        if not any(D) or _real_roots(D, plo, phi):
            return {}, False, f"singular for some {p} in its box: not solved as a system"
        s_ = _upeval(D, plo) > 0
        if sign is None:
            sign = s_
        elif s_ != sign:
            return {}, False, "the determinant changes sign over the box: not solved as a system"
        dD = _upderiv(D)
        for c, u in enumerate(unknowns):
            N = _udet([row[:c] + [bv[i]] + row[c + 1:] for i, row in enumerate(Mx)])
            vals = [_upeval(N, plo) / _upeval(D, plo), _upeval(N, phi) / _upeval(D, phi)]
            crit = _upadd(_upmul(_upderiv(N), D), _upmul(N, dD), -1)
            ivs = []
            if any(crit):
                for l, h in _real_roots(crit, plo, phi):
                    if l == h:
                        vals.append(_upeval(N, l) / _upeval(D, l))
                    else:
                        exact = False
                        ivs.append(_iv_div(_upeval_iv(N, (l, h)), _upeval_iv(D, (l, h))))
            cand_lo = min(vals + [iv[0] for iv in ivs])
            cand_hi = max(vals + [iv[1] for iv in ivs])
            lo[u] = cand_lo if u not in lo or cand_lo < lo[u] else lo[u]
            hi[u] = cand_hi if u not in hi or cand_hi > hi[u] else hi[u]
    return {u: (lo[u], hi[u]) for u in unknowns}, exact, None


_LAST_AFFINE = [None]     # the affine forms of the last system solved by superposition: ({u: (c0, {p: c})}, params)


def _solve_param_system(qs, atoms):
    """Ranges of the unknowns of a linear system whose coefficients carry
    parameters. Returns (ranges {name: (lo, hi)}, contributors, reason): ranges
    is empty and reason says why whenever the exact class does not hold."""
    _LAST_AFFINE[0] = None
    pc = _param_corners(qs, atoms, one_rank_many=True)
    if pc["reason"] is None and pc.get("rank_many"):
        ranges, exact, why = _solve_rank_many(pc, qs)
        if why:
            return {}, set(), why
        p = pc["rank_many"]
        loose = sorted({u for names in pc["skipped"] for u in names if u in pc["unknowns"]})
        note = (f"{p} has rank > 1: its extremes taken at the ends and at the real critical points"
                + ("" if exact else " (an irrational one enclosed, so the range may be wider than the truth)"))
        if loose:
            exact = False
            note += (f"; exact over the linear rows only: {', '.join(loose)} also appear in an "
                     f"equality the system could not read")
        return ranges, pc["contributors"], ("RANK_MANY:" + ("exact:" if exact else "outer:") + note)
    if pc["reason"] == "" and pc["params"] and not pc["in_A"] and len(pc["rows"]) >= 2:
        # PARAMETERS ONLY ON THE RIGHT-HAND SIDE, TWO OR MORE EQUALITIES (gap Z3, 2026-10-10).
        # MEASURED before this: (x + y == p) & (x - y == q) left x and y at (-inf, inf) —
        # not "outer", unbounded. x = A^-1 b(p) with A constant and b multilinear in the
        # boxes, so x is multilinear too and its range is attained at the corners: EXACT.
        # One equality stays where it was (the hull narrowing, the multilinear step).
        pc = _param_corners(qs, atoms, rhs_only_ok=True)
    if pc["reason"] is not None:
        return {}, set(), (pc["reason"] or None)
    lo, hi = {}, {}
    if pc.get("affine"):
        _LAST_AFFINE[0] = (pc["affine"], list(pc["params"]))
        box = {p: (qs[p]["lo"], qs[p]["hi"]) for p in pc["params"]}
        for u, (c0, coef) in pc["affine"].items():
            lo[u], hi[u] = affine_range(c0, coef, box)
    for _, x in pc["corners"]:
        for u, xv in x.items():
            lo[u] = xv if u not in lo or xv < lo[u] else lo[u]
            hi[u] = xv if u not in hi or xv > hi[u] else hi[u]
    # AN EQUALITY LEFT OUT STILL CONSTRAINS (prose review, 2026-10-09): a row not
    # linear in the unknowns (I*I == ..., a division by an unknown) is not part
    # of the system; the hull above is then exact for the LINEAR rows only and,
    # for the unknowns that row mentions, a sound outer range — said so here.
    loose = sorted({u for names in pc["skipped"] for u in names if u in pc["unknowns"]})
    note = None
    if loose:
        note = (f"exact over the linear rows only: {', '.join(loose)} also appear in an "
                f"equality the system could not read, so their ranges may be wider than the truth")
    return {u: (lo[u], hi[u]) for u in pc["unknowns"]}, pc["contributors"], note


def _solve_monomial_system(qs, atoms):
    """Exact elimination over the equalities, x and x² as SEPARATE columns.

    The curator's plot (2026-09-24): `area == s*s & area - 2*s + 5 == 0`. No
    equality alone is one parabola in one unknown, and the linear system has
    one usable row in two unknowns. With each power of each name its own
    column, elimination is still exact linear algebra over Fractions, and
    every row it derives is a CONSEQUENCE of the equalities: a row left in
    ONE name is solved outright (a line pins it, a parabola goes to the
    discriminant), and 0 = c != 0 refutes. Names that never appear squared
    are eliminated first, so what is left speaks of the rest.
    Returns (rows in one name as (name, p, q, c), inconsistent, contributors)."""
    eqs, contributors = [], set()
    for kind, e1, e2, chunk in atoms.values():
        if kind != "eq":
            continue
        seen = set()
        try:
            c, terms, _, _ = _poly(("sub", e1, e2), qs, [0], seen)
        except (_NotLinear, KeyError, _NoReadings):
            continue
        row = {}
        for key, (p, q, nm) in terms.items():
            if key != nm:                    # a sample's occurrence
                row = None
                break
            for deg, coef in ((1, p), (2, q)):
                if coef:
                    row[(nm, deg)] = row.get((nm, deg), Fraction(0)) + coef
        if row is None:
            continue
        row = {k: v for k, v in row.items() if v != 0}
        if not row:
            # A ROW OF CONSTANTS is the judge's, not the system's: 4 + 4 == 10
            # with 10 on credit is ON CREDIT (false, on a ground not yet
            # earned), and deciding it here as "inconsistent" laundered that
            # into REFUTED. Caught by conformance/solver_table.py, 2026-09-24:
            # 24 of 336 cases moved; the linear system has always skipped them.
            continue
        contributors |= seen
        eqs.append((row, -c))
    if not eqs:
        return [], False, set()
    squared = {nm for row, _ in eqs for (nm, deg) in row if deg == 2}
    cols = sorted({k for row, _ in eqs for k in row},
                  key=lambda k: (k[0] in squared, k[0], k[1]))
    mat = [[Fraction(row.get(k, 0)) for k in cols] + [Fraction(rhs)]
           for row, rhs in eqs]
    r = 0
    for col in range(len(cols)):
        piv = next((i for i in range(r, len(mat)) if mat[i][col] != 0), None)
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        f = mat[r][col]
        mat[r] = [x / f if x else x for x in mat[r]]
        for i in range(len(mat)):
            if i != r and mat[i][col] != 0:
                k = mat[i][col]
                mat[i] = _axpy(mat[i], k, mat[r])
        r += 1
    single = []
    for row in mat:
        nz = [cols[i] for i, x in enumerate(row[:-1]) if x != 0]
        if not nz:
            if row[-1] != 0:
                return [], True, contributors
            continue
        names = {nm for nm, _ in nz}
        if len(names) == 1:
            nm = names.pop()
            coef = {deg: row[i] for i, (n2, deg) in enumerate(cols) if n2 == nm}
            single.append((nm, coef.get(1, Fraction(0)), coef.get(2, Fraction(0)),
                           -row[-1]))
    return single, False, contributors


def _solve_linear_system(qs, atoms):
    """Exact rational elimination over the EQUALITY constraints.

    Interval propagation alone cannot do simultaneous equations: to narrow
    a you need b's box finite and vice versa, so two unbounded unknowns
    sit there forever (measured, before this was written). On the linear
    fragment we do not have to propagate at all — we can solve. Gaussian
    elimination over Fractions, exact, and it also detects an inconsistent
    system, which is a refutation rather than a stall."""
    eqs, contributors = [], set()
    for kind, e1, e2, chunk in atoms.values():
        if kind != "eq":
            continue
        seen = set()
        try:
            c, terms, _, _ = _linear(("sub", e1, e2), qs, [0], seen)
        except (_NotLinear, KeyError):
            continue
        contributors |= seen
        row = {}
        for _, (coef, nm) in terms.items():
            if qs[nm].get("sample"):
                row = None
                break
            row[nm] = row.get(nm, Fraction(0)) + coef
        if row:
            eqs.append((row, -c, chunk))
    if not eqs:
        return {}, None, set()
    names = sorted({n for row, _, _ in eqs for n in row})
    mat = [[Fraction(row.get(n, 0)) for n in names] + [Fraction(rhs)]
           for row, rhs, _ in eqs]
    r = 0
    for col in range(len(names)):
        piv = next((i for i in range(r, len(mat)) if mat[i][col] != 0), None)
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        f = mat[r][col]
        mat[r] = [x / f if x else x for x in mat[r]]
        for i in range(len(mat)):
            if i != r and mat[i][col] != 0:
                k = mat[i][col]
                mat[i] = _axpy(mat[i], k, mat[r])
        r += 1
    pinned = {}
    for row in mat:
        nz = [i for i, x in enumerate(row[:-1]) if x != 0]
        if not nz and row[-1] != 0:
            return {}, "inconsistent", contributors
        if len(nz) == 1:
            pinned[names[nz[0]]] = row[-1] / row[nz[0]]
    return pinned, None, contributors


def _is_ground(q):
    """A quantity CARRIES A GROUND when it bounds something: a pinned value or
    a finite end. An unknown asked for with `?` spans the whole line and
    grounds nothing: its `credit` is the absence of a ground, not a bad one.
    The curator's word, 2026-09-24: an unknown is the question, not a source."""
    return not (q["lo"] == -INF and q["hi"] == INF)


def _grounds_of(names, qs, orig):
    """The ORIGINAL grounds these quantities rest on, through every derivation
    that produced them (a derived quantity records its own `grounds`)."""
    out = set()
    for n in names:
        if qs[n].get("grounds") is not None:
            out |= set(qs[n]["grounds"])
        elif _is_ground(orig[n]):
            out.add(n)
    return out


def _prov_of(grounds, orig):
    """Earned exactly when every ground is: the provenance invariant, now
    over grounds rather than over every name a derivation touched."""
    return EARNED if all(orig[g]["prov"] == EARNED for g in grounds) else CREDIT


def _own(name, qs, orig):
    """The grounds of `name`'s own current box (its bounds enter a narrowing)."""
    return _grounds_of([name], qs, orig)


def _narrow_quadratic(kind, e1, e2, chunk, qs, log, orig=None):
    """Apply `_quadratic` to the ledger: 'empty', 'moved' or None.

    A piece that is one exact point is a DERIVED value and takes the
    provenance of the derivation, as exact elimination does; a piece that
    is still a box keeps the unknown's own. Pieces off the unknown's
    lattice are dropped (an integer x with x*x == 2 has no reading). Two
    root points are kept as `roots` on the hull, for the judge to try each."""
    got = _quadratic(kind, e1, e2, qs)
    if got is None:
        return None
    name, pieces, seen, exact = got
    return _apply_pieces(kind, name, pieces, seen, chunk, qs, log, orig or qs, exact)


def _apply_pieces(kind, name, pieces, seen, chunk, qs, log, orig=None, exact=()):
    """Narrow `name` to `pieces` (from `_parabola_pieces`): 'empty', 'moved'
    or None. An exact root is a DERIVED value: its grounds are the grounds of
    the equation's other quantities. A piece that is still a box is also
    bounded by `name`'s own box, so those grounds join. Pieces off the
    lattice are dropped (an integer x with x*x == 2 has no reading); two root
    points are kept as `roots` on the hull, for the judge to try each."""
    orig = orig or qs
    q = qs[name]
    grounds = _grounds_of(sorted(seen - {name}), qs, orig)
    own = _own(name, qs, orig)
    kept = []
    for lo, hi in pieces:
        point = lo == hi
        g = grounds if point else grounds | own
        pq = qty(lo, hi, _prov_of(g, orig),
                 ("derived:" + ",".join(sorted(g))) if g else None,
                 discrete=q["discrete"], unit=q["unit"], sample=False)
        if pq.get("no_readings"):
            continue
        pq["root"] = kind == "eq"    # an answer to show, not a box to narrow
        pq["grounds"] = pq["derived_from"] = sorted(g)
        if not point:
            # the clamp of an irrational root carries the root itself, so the
            # judge can read the claim at it exactly (znum.QSqrt)
            for e in exact:
                if isinstance(e, QSqrt) and (e - lo).sign() >= 0 and (hi - e).sign() >= 0:
                    pq["exact"] = e
                    break
        kept.append(pq)
    if not kept:
        log.append(f"{name}: no {typename(q['discrete'])} value in its box "
                   f"makes [{chunk}] true (from the discriminant)")
        qs[name] = dict(q, empty=True, empty_grounds=sorted(grounds | own))
        return "empty"
    if len(kept) == 1:
        new = kept[0]
    else:
        g = set().union(*(k["grounds"] for k in kept))
        new = qty(kept[0]["lo"], kept[-1]["hi"], _prov_of(g, orig),
                  ("derived:" + ",".join(sorted(g))) if g else None,
                  discrete=q["discrete"], unit=q["unit"], sample=False)
        new["grounds"] = new["derived_from"] = sorted(g)
        if kind == "eq":
            new["roots"] = kept
    if (new["lo"], new["hi"]) == (q["lo"], q["hi"]) and \
            len(new.get("roots") or []) == len(q.get("roots") or []) and \
            (new.get("exact") is None or q.get("exact") is not None):
        return None                  # nothing new: same box, same roots, no new exact value
    qs[name] = new
    shown = (" or ".join(f"{fmt(k['lo'])}" if k["lo"] == k["hi"]
                         else f"[{fmt(k['lo'])}, {fmt(k['hi'])}]" for k in kept))
    log.append(f"{name} -> {shown} by [{chunk}] (from the discriminant)")
    return "moved"


def _mlin_eq(kind, e1, e2, qs):
    """`name == E` where E is MULTILINEAR in the other quantities (each to the
    first power, names correlated): the name lies in E's range over their boxes,
    and that range is EXACT — a multilinear expression is linear in each name with
    the others fixed, so its extremes sit at the corners (`_ev_mlin`).

    WHY (2026-10-09, the universal stand's probe tasks, gap Z2): tau == R*C,
    Tj == Ta + P*(Rjc + Rcs + Rsa) and V == N*(Vcell - I*r) — a quantity defined
    by a PRODUCT of toleranced quantities — left the name at (-inf, inf): the
    linear reading refuses a product of two boxes, the parabola and polynomial
    readings want one name. Three of five tasks hit it; the exact corners were
    already here for comparisons. Only the defined name is narrowed: the boxes
    on the other side are not read backwards. Returns (name, lo, hi, seen) or None."""
    if kind != "eq":
        return None
    for side, other in ((e1, e2), (e2, e1)):
        if not isinstance(side, str) or side not in qs:
            continue
        q = qs[side]
        if q.get("sample") or (q["lo"] == q["hi"] and not isinstance(q["lo"], float)):
            continue
        names = {n for n in _names_in(other) if n in qs}
        if side in names:
            continue
        try:
            got = _ev_mlin(other, qs)
        except (_NoReadings, ZeroDivisionError):
            continue
        if got is None:
            continue
        (lo, hi), _, used, _, _ = got
        if lo in (INF, -INF) or hi in (INF, -INF) or isinstance(lo, float) or isinstance(hi, float):
            continue
        return side, lo, hi, set(used) | names
    return None


class _NotAffine(Exception):
    pass


def _lin_in(e, U):
    """e as  rest + sum_u coef_u * u  over the names U, every coefficient and the rest a tree free of U:
    {None: rest, u: coef}. Raises _NotAffine where e is not linear in U."""
    if isinstance(e, str):
        return {e: Fraction(1)} if e in U else {None: e}
    if not isinstance(e, tuple):
        return {None: e}
    op = e[0]
    if op == "sum":
        out = {None: Fraction(0)}
        for a in e[1]:
            out = _lin_merge(out, _lin_in(a, U), "add")
        return out
    if op in ("add", "sub") and len(e) == 3:
        return _lin_merge(_lin_in(e[1], U), _lin_in(e[2], U), op)
    if op == "mul" and len(e) == 3:
        a, b = _lin_in(e[1], U), _lin_in(e[2], U)
        if set(a) == {None}:
            return {k: ("mul", a[None], t) for k, t in b.items()}
        if set(b) == {None}:
            return {k: ("mul", t, b[None]) for k, t in a.items()}
        raise _NotAffine("a product of two unknowns")
    if op == "div" and len(e) == 3:
        a, b = _lin_in(e[1], U), _lin_in(e[2], U)
        if set(b) != {None}:
            raise _NotAffine("a division by an unknown")
        return {k: ("div", t, b[None]) for k, t in a.items()}
    if _names_in(e) & set(U):
        raise _NotAffine(f"{op} of an unknown")
    return {None: e}


def _lin_merge(a, b, op):
    out = dict(a)
    for k, t in b.items():
        if k in out:
            out[k] = (op, out[k], t)
        else:
            out[k] = t if op == "add" else ("sub", Fraction(0), t)
    return out


def _affine_def_eq(kind, e1, e2, qs, affine):
    """`name == E` with E LINEAR in the unknowns of a system solved by superposition (2026-10-20, the bridge girder:
    the deflection, a sum over 45 bars of N_i n_i L_i / (E_i A_i), read by intervals with each N_i's own range, lost
    the loads' correlation — the designs at the limit stayed OPEN, and they are the optimum). Each unknown is
    u = c0 + sum_p c_p p; with them put in, E = a0 + sum_p a_p p, the a's trees of the OTHER quantities. When every
    a_p keeps one sign over the box, each p is taken at the end its sign picks (lean/ZSuperpose `term_low` /
    `term_high`, pointwise for every value of the other quantities); what is left is read by intervals — sound, and
    narrow when each other quantity appears once. Returns (name, lo, hi, seen) or None."""
    if kind != "eq" or affine is None:
        return None
    aff, params = affine
    U = {u for u, (c0, cs) in aff.items() if cs}            # unknowns that move with the parameters
    for side, other in ((e1, e2), (e2, e1)):
        if not isinstance(side, str) or side not in qs or side in aff:
            continue
        q = qs[side]
        if q.get("sample") or (q["lo"] == q["hi"] and not isinstance(q["lo"], float)):
            continue
        names = {n for n in _names_in(other) if n in qs}
        if side in names or not (names & U):
            continue
        try:
            parts = _lin_in(other, U)
        except _NotAffine:
            continue
        # like coefficients first: the same tree from several unknowns adds as NUMBERS (x/k + y/k: the 1/k's of p
        # sum to 1/k, of q to 0 exactly — read one by one, the zero became [-1/4, 1/4] and its sign unknown)
        g0, gp = {}, {p: {} for p in params}
        for u, coef in parts.items():
            if u is None:
                continue
            c0, cs = aff[u]
            g0[coef] = g0.get(coef, Fraction(0)) + c0
            for p, c in cs.items():
                gp[p][coef] = gp[p].get(coef, Fraction(0)) + c

        def build(base, groups):
            t = base
            for coef, k in groups.items():
                if k != 0:
                    t = ("add", t, ("mul", coef, k))
            return t
        a0 = build(parts.get(None, Fraction(0)), g0)
        ap = {p: build(Fraction(0), gp[p]) for p in params}
        if any(n in params for t in [a0] + list(ap.values()) for n in _names_in(t)):
            continue                                        # a parameter also in a coefficient: not affine in it
        seen = set(names)
        try:
            pick_lo, pick_hi = {}, {}
            for p, t in ap.items():
                iv, _, used, _, _ = _ev(t, qs)
                if iv is None:
                    raise _NotAffine("an unread coefficient")
                seen |= set(used)
                plo, phi = qs[p]["lo"], qs[p]["hi"]
                if iv[0] >= 0:
                    pick_lo[p], pick_hi[p] = plo, phi
                elif iv[1] <= 0:
                    pick_lo[p], pick_hi[p] = phi, plo
                else:
                    raise _NotAffine("a coefficient changes sign over the box")
            # the ends, built PER COEFFICIENT: each coefficient tree once, times its number at the picked corner —
            # a quantity in one coefficient is read once (the 45 moduli of the girder, each in one bar's term; built
            # per parameter, each modulus sat in all twelve sums and the reading widened ~10 %)
            def ends(pick):
                t = parts.get(None, Fraction(0))
                for coef in g0.keys() | {c for gq in gp.values() for c in gq}:
                    k = g0.get(coef, Fraction(0)) + sum((gp[p].get(coef, Fraction(0)) * pick[p] for p in params),
                                                        Fraction(0))
                    if k != 0:
                        t = ("add", t, ("mul", coef, k))
                return t
            ivl, _, ul, _, _ = _ev(ends(pick_lo), qs)
            ivh, _, uh, _, _ = _ev(ends(pick_hi), qs)
        except (_NotAffine, _NoReadings, ZeroDivisionError, KeyError, ValueError):
            continue
        if ivl is None or ivh is None:
            continue
        lo, hi = ivl[0], ivh[1]
        if any(v in (INF, -INF) or isinstance(v, float) for v in (lo, hi)):
            continue
        return side, lo, hi, seen | set(ul) | set(uh) | set(params)
    return None


def _iv_eq(kind, e1, e2, qs):
    """`name == E` where E is NOT multilinear (a name squared, a division by a
    box): the name lies in E's INTERVAL reading over the boxes — sound (it never
    excludes a value the table allows), possibly wider than the truth, because
    each occurrence of a name is read on its own (I*I*R with I and R tied by
    the system).

    WHY (2026-10-09, the universal stand, gap Z1): P1 == I*I*R1 and
    f == 1/(2*pi*tau) stayed at (-inf, inf) after the system had bounded I and
    tau exactly; power and frequency are everywhere. Logged as an interval
    reading, never as exact. Returns (name, lo, hi, seen) or None."""
    if kind != "eq":
        return None
    for side, other in ((e1, e2), (e2, e1)):
        if not isinstance(side, str) or side not in qs:
            continue
        q = qs[side]
        if q.get("sample") or (q["lo"] == q["hi"] and not isinstance(q["lo"], float)):
            continue
        names = {n for n in _names_in(other) if n in qs}
        if side in names:
            continue
        try:
            iv, _, used, _, _ = _ev(other, qs)
        except (_NoReadings, ZeroDivisionError, KeyError):
            continue
        if iv is None:
            continue
        lo, hi = iv
        if lo in (INF, -INF) or hi in (INF, -INF) or isinstance(lo, float) or isinstance(hi, float):
            continue
        return side, lo, hi, set(used) | names
    return None


def _committed_atoms(core):
    """The comparisons the claim COMMITS to: those joined by `&` at the top
    level, through parentheses that only wrap. Under | ~ -> ^ <-> a
    comparison is one possibility, not a constraint.

    MEASURED 2026-09-24: every equality was taken as a constraint wherever
    it stood, so with x = ? `x == 2 | x == 3`, `~(x == 2)` and
    `x == 2 -> x == 3` came back REFUTED, and 71 of 336 claims built from
    atoms with every connective were refuted though an integer made them
    true (126 after the same day's quadratic path, which inherited it).
    The docstring above always said "conjunctions only"; the code did not."""
    out = set()

    def walk(t):
        t = t.strip()
        while t.startswith("(") and _closes_last(t, 0):
            t = t[1:-1].strip()
        parts, depth, cur = [], 0, []
        for ch in t:
            depth += (ch == "(") - (ch == ")")
            if ch == "&" and depth == 0:
                parts.append("".join(cur))
                cur = []
            else:
                cur.append(ch)
        parts.append("".join(cur))
        if len(parts) > 1:
            for part in parts:
                walk(part)
        elif re.fullmatch(r"nc\d+", t):
            out.add(t)

    walk(core)
    return out


def _committed_disjunctions(core):
    """The top-level conjuncts that are a disjunction of comparisons alone:
    `nc1 | nc2 | nc3`, through parentheses that only wrap. Each is a set of
    alternatives the claim commits to: one of them holds."""
    groups = []

    def split(t, sep):
        parts, depth, cur = [], 0, []
        for ch in t:
            depth += (ch == "(") - (ch == ")")
            if ch == sep and depth == 0:
                parts.append("".join(cur))
                cur = []
            else:
                cur.append(ch)
        parts.append("".join(cur))
        return parts

    def unwrap(t):
        t = t.strip()
        while t.startswith("(") and _closes_last(t, 0):
            t = t[1:-1].strip()
        return t

    def walk(t):
        t = unwrap(t)
        conj = split(t, "&")
        if len(conj) > 1:
            for part in conj:
                walk(part)
            return
        alts = [unwrap(a) for a in split(t, "|")]
        if len(alts) > 1 and all(re.fullmatch(r"nc\d+", a) for a in alts):
            groups.append(alts)

    walk(core)
    return groups


def _disjunction_pieces(group, atoms, qs):
    """ONE OF SEVERAL EQUALITIES OF ONE UNKNOWN (the curator's word,
    2026-09-24: read "x == 2 | x == 3" as the set of its roots). Each
    alternative must be an equality that pins the same non-sample unknown to
    points — a line to one, a parabola to its roots — and the unknown lies in
    the union. Returns (name, pieces, seen), or None when any alternative is
    something else: then the disjunction narrows nothing, as before."""
    name, pieces, seen, exact = None, [], set(), []
    for atom in group:
        kind, e1, e2, _chunk = atoms[atom]
        if kind != "eq":
            return None
        got = _exact_eq(kind, e1, e2, qs)     # x == E, E exact (a solved root)
        if got is not None and (name is None or got[0] == name):
            name = got[0]
            pieces.extend(got[1])
            seen |= got[2]
            exact.extend(got[3])
            continue
        try:
            c, terms, _, _ = _poly(("sub", e1, e2), qs, [0], seen)
        except (_NotLinear, KeyError, _NoReadings):
            got_u = _upoly_roots(kind, e1, e2, qs)     # a higher degree alternative
            if got_u is None or (name is not None and got_u[0] != name):
                return None
            name = got_u[0]
            pieces.extend(got_u[1])
            seen |= got_u[2]
            exact.extend(got_u[3])
            continue
        live = [(k, t) for k, t in terms.items() if t[0] != 0 or t[1] != 0]
        if len(live) != 1:
            return None
        key, (p, q, nm) = live[0]
        if key != nm or (name is not None and nm != name):
            return None
        name = nm
        got = _parabola_pieces("eq", p, q, c, qs[nm])
        if got is None:
            return None
        pieces.extend(got)
        exact.extend(_exact_roots(p, q, c))
    pieces = sorted(set(pieces))
    return name, pieces, seen, exact


def narrow(quantities, formula, rounds=MAX_ROUNDS, orig=None):
    """Push every comparison of the formula back onto its quantities until
    nothing moves. Returns (quantities, log) — the log names each step, so
    a narrowed value can always say who narrowed it."""
    qs = {n: dict(q) for n, q in quantities.items()}
    orig = dict(orig or quantities)    # the sheet as given: where grounds live
    core, atoms = extract_comparisons(formula, qs)
    for k, v in qs.items():            # a literal interval in the claim is a
        orig.setdefault(k, v)          # declared quantity too (`_lit`, credit)
    committed = _committed_atoms(core)
    alternatives = _committed_disjunctions(core)
    all_atoms = atoms
    atoms = {k: v for k, v in atoms.items() if k in committed}
    log = []
    pinned, bad, contributors = _solve_linear_system(qs, atoms)
    if bad == "inconsistent":
        first = sorted(qs)[0]
        log.append("the equalities are inconsistent as a system")
        qs[first] = dict(qs[first], empty=True,
                         empty_grounds=sorted(_grounds_of(contributors, qs, orig)))
        return qs, log
    for name, value in sorted(pinned.items()):
        q = qs[name]
        grounds = _grounds_of(sorted(contributors - {name}), qs, orig)
        if not (q["lo"] <= value <= q["hi"]):
            log.append(f"{name}: forced to {fmt(value)}, outside its box")
            qs[name] = dict(q, empty=True, empty_grounds=sorted(
                grounds | _own(name, qs, orig)))
            return qs, log
        # a DERIVED value takes its provenance from the derivation, not
        # from whatever the unknown was declared to be. An unknown is
        # `credit` because its bounds were unwitnessed; once the equations
        # force it out of earned quantities, the value IS earned — and if
        # any contributor rides credit, so does the answer.
        # ... and its grounds are the grounds of the equations' other
        # quantities; another UNKNOWN is the question, not a source, so a
        # value derived from constants and earned rows is earned (the
        # curator's word, 2026-09-24: x + y = 10, x - y = 2 came out credit)
        derived_prov = _prov_of(grounds, orig)
        pinned_q = qty(value, value, derived_prov,
                       "derived:" + ",".join(sorted(grounds)) if grounds else None,
                       discrete=q["discrete"], unit=q["unit"], sample=False)
        pinned_q["grounds"] = pinned_q["derived_from"] = sorted(grounds)
        # KEEP THE TWO EMPTINESSES APART (2026-08-12). A quantity DECLARED
        # with no reading is E: the sheet cannot be judged at all. A value
        # DERIVED onto a point the lattice does not contain is something
        # else entirely — the judging succeeded and found no solution, so
        # the claim is REFUTED. Same empty set, opposite meanings: one is a
        # broken description, the other is an answer.
        if pinned_q.get("no_readings"):
            log.append(f"{name}: {fmt(value)} is off the "
                       f"{typename(q['discrete'])} lattice — no solution")
            qs[name] = dict(q, empty=True, empty_grounds=sorted(grounds))
            return qs, log
        qs[name] = pinned_q
        log.append(f"{name} = {fmt(value)} by exact elimination"
                   f" ({derived_prov})")
    # PARAMETERS IN THE COEFFICIENTS (MATRIX-DESIGN.md, 2026-10-09): what the
    # exact elimination above could not read — a box times an unknown — read as
    # one system and solved at the corners when that is exact; otherwise the log
    # says which condition failed and nothing is touched.
    ranges, pcontrib, why = _solve_param_system(qs, atoms)
    affine_sys = _LAST_AFFINE[0]
    how = "exact at the corners" if not (ranges and why) else "at the corners, over the linear rows"
    if why and why.startswith("RANK_MANY:"):
        _, kind_rm, text_rm = why.split(":", 2)
        how = ("exact at the corners and at the critical points" if kind_rm == "exact"
               else "at the corners and the critical points, an irrational one enclosed")
        why = text_rm
    if why:
        log.append(why)
    for name, (vlo, vhi) in sorted(ranges.items()):
        q = qs[name]
        lo, hi = max(q["lo"], vlo), min(q["hi"], vhi)
        if lo > hi:
            log.append(f"{name}: the system forces [{fmt(vlo)}, {fmt(vhi)}], outside its box")
            qs[name] = dict(q, empty=True, empty_grounds=sorted(
                _grounds_of(sorted(pcontrib - {name}), qs, orig) | _own(name, qs, orig)))
            return qs, log
        grounds = _grounds_of(sorted(pcontrib - {name}), qs, orig)
        nq = qty(lo, hi, _prov_of(grounds, orig),
                 "derived:" + ",".join(sorted(grounds)) if grounds else None,
                 discrete=q["discrete"], unit=q["unit"], sample=False)
        if nq.get("no_readings"):
            log.append(f"{name}: [{fmt(lo)}, {fmt(hi)}] holds no point of its "
                       f"{typename(q['discrete'])} lattice — no solution")
            qs[name] = dict(q, empty=True, empty_grounds=sorted(grounds))
            return qs, log
        nq["grounds"] = nq["derived_from"] = sorted(grounds)
        qs[name] = nq
        log.append(f"{name} -> [{fmt(lo)}, {fmt(hi)}] by the system over its parameters, "
                   f"{how} ({_prov_of(grounds, orig)})")
    single, bad, contributors = _solve_monomial_system(qs, atoms)
    if bad:
        first = sorted(qs)[0]
        log.append("the equalities are inconsistent as a system "
                   "(each power of a name its own column)")
        qs[first] = dict(qs[first], empty=True,
                         empty_grounds=sorted(_grounds_of(contributors, qs, orig)))
        return qs, log
    for name, p, q2, c in single:
        if qs[name].get("sample") or qs[name]["lo"] == qs[name]["hi"]:
            continue
        pieces = _parabola_pieces("eq", p, q2, c, qs[name])
        if pieces is None:
            continue
        if _apply_pieces("eq", name, pieces, contributors, "the system",
                         qs, log, orig, _exact_roots(p, q2, c)) == "empty":
            return qs, log
    eq_uses = {}                       # in how many committed equalities each name appears
    for _k, _a, _b, _c in atoms.values():
        if _k == "eq":
            for _n in _names_in(_a) | _names_in(_b):
                eq_uses[_n] = eq_uses.get(_n, 0) + 1
    for _ in range(rounds):
        moved = False
        for atom, (kind, e1, e2, chunk) in atoms.items():
            got = _exact_eq(kind, e1, e2, qs)
            if got is not None:
                name_x, pieces_x, seen_x, exact_x = got
                step = _apply_pieces("eq", name_x, pieces_x, seen_x, chunk, qs, log,
                                     orig, exact_x)
                if step == "empty":
                    return qs, log
                if step == "moved":
                    moved = True
                    continue
            seen = set()   # every name READ, pinned ones too: a pinned t is a
            try:           # constant to the arithmetic but still a ground
                c, terms, _, _ = _linear(("sub", e1, e2), qs, [0], seen)
            except (_NotLinear, KeyError):
                step = _narrow_quadratic(kind, e1, e2, chunk, qs, log, orig)
                if step is None:
                    got_u = _upoly_roots(kind, e1, e2, qs)
                    if got_u is not None:
                        step = _apply_pieces("eq", got_u[0], got_u[1], got_u[2], chunk,
                                             qs, log, orig, got_u[3])
                if step is None:
                    got_m = _affine_def_eq(kind, e1, e2, qs, affine_sys)
                    how_m = ("affine in the system's parameters, each at the end its coefficient's sign picks; the "
                             "rest by interval reading, sound")
                    if got_m is None:
                        got_m = _mlin_eq(kind, e1, e2, qs)
                        how_m = "multilinear, exact at the corners"
                    if got_m is None:
                        got_m = _iv_eq(kind, e1, e2, qs)
                        how_m = "interval reading, sound, may be wider than the truth"
                    # A DEFINITION, NOT A SYSTEM (2026-10-09, test_quadratic): with
                    # u == s*s - 3*s & u - 2*s + 3 == 0 the two steps fed each other —
                    # u from s here, s from u by the linear row — every round a finer
                    # fraction, until numbers past 4300 digits. A name equated in
                    # another equality too belongs to the system readings above.
                    if got_m is not None and eq_uses.get(got_m[0], 0) > 1:
                        got_m = None
                    if got_m is not None:
                        name_m, mlo, mhi, seen_m = got_m
                        qm = qs[name_m]
                        lo, hi = max(qm["lo"], mlo), min(qm["hi"], mhi)
                        if (lo, hi) != (qm["lo"], qm["hi"]):
                            g = (_grounds_of(sorted(seen_m - {name_m}), qs, orig)
                                 | _own(name_m, qs, orig))
                            if lo > hi:
                                log.append(f"{name_m}: emptied by [{chunk}] (its range "
                                           f"[{fmt(mlo)}, {fmt(mhi)}], {how_m})")
                                qs[name_m] = dict(qm, lo=lo, hi=hi, empty=True,
                                                  empty_grounds=sorted(g))
                                return qs, log
                            nm = qty(lo, hi, _prov_of(g, orig),
                                     ("derived:" + ",".join(sorted(g))) if g else None,
                                     discrete=qm["discrete"], unit=qm["unit"], sample=False)
                            nm["grounds"] = nm["derived_from"] = sorted(g)
                            qs[name_m] = nm
                            log.append(f"{name_m} -> [{fmt(nm['lo'])}, {fmt(nm['hi'])}] by [{chunk}], "
                                       f"{how_m} ({_prov_of(g, orig)})")
                            step = "moved"
                if step == "empty":
                    return qs, log
                moved = moved or step == "moved"
                continue                     # outside the linear fragment
            names = {nm for _, (_, nm) in terms.items()}
            for name in sorted(names):
                q = qs[name]
                if q.get("sample"):
                    continue                 # occurrences, not one thing
                got = _hull(kind, c, terms, name, qs)
                if got is None:
                    continue
                glo, ghi, slo, shi = got
                # a STRICT bound on a lattice is one step tighter: age > 10
                # over the integers means age >= 11, and saying [10, 14] for
                # "older than 10, younger than 14" would be an answer nobody
                # asked for (measured: it was the first thing this got wrong)
                step = _step(q["discrete"])
                if step is not None:
                    if shi and ghi != INF and (ghi / step).denominator == 1:
                        ghi = ghi - step
                    if slo and glo != -INF and (glo / step).denominator == 1:
                        glo = glo + step
                lo, hi = max(q["lo"], glo), min(q["hi"], ghi)
                if lo == q["lo"] and hi == q["hi"]:
                    continue
                # its grounds: the other quantities' and its own box's (an
                # unknown's `?` box grounds nothing; see `_is_ground`)
                # (MEASURED 2026-09-24: reading only `names`, the varying ones,
                # x <= t with t on credit gave x an EARNED bound from nothing)
                g = (_grounds_of(sorted((names | seen) - {name}), qs, orig)
                     | _own(name, qs, orig))
                if lo > hi:
                    log.append(f"{name}: emptied by [{chunk}]")
                    qs[name] = dict(q, lo=lo, hi=hi, empty=True,
                                    empty_grounds=sorted(g))
                    return qs, log
                # the type has the last word: round to the lattice
                narrowed = qty(lo, hi, _prov_of(g, orig),
                               ("derived:" + ",".join(sorted(g))) if g else None,
                               discrete=q["discrete"], unit=q["unit"],
                               sample=q.get("sample", False))
                # WHO PAID FOR THIS BOUND — recorded here, where it is
                # known, instead of being reconstructed downstream from
                # the witness text. Reconstructing it was a real bug
                # (found by conformance/solver_table.py on its first run):
                # a narrowed quantity keeps its ORIGINAL witness, so
                # `earned:doc` was read as the source quantity `doc` and
                # crashed on lookup — and would silently have attributed
                # the value to the wrong source had a document ever been
                # named like a quantity.
                narrowed["grounds"] = narrowed["derived_from"] = sorted(g)
                qs[name] = narrowed
                log.append(f"{name} -> [{fmt(narrowed['lo'])}, "
                           f"{fmt(narrowed['hi'])}] by [{chunk}]")
                moved = True
        for group in alternatives:
            got = _disjunction_pieces(group, all_atoms, qs)
            if got is None or qs[got[0]].get("sample"):
                continue
            name, pieces, seen, exact = got
            chunk = " | ".join(all_atoms[a][3] for a in group)
            step = _apply_pieces("eq", name, pieces, seen, chunk, qs, log, orig, exact)
            if step == "empty":
                return qs, log
            moved = moved or step == "moved"
        if not moved:
            break
    return qs, log


def _no_solution(qs, log, empty, sheet):
    """No value makes the claim true. Resting only on earned grounds (and
    constants, and types) that is a refutation; resting on a ground that is
    still on credit it is not one yet: ON CREDIT, toward F, with the cure
    named. The curator's word, 2026-09-24: `x == k & x == j` with k on
    credit came back REFUTED, which the judge itself would never say."""
    grounds = sorted({g for n in empty for g in (qs[n].get("empty_grounds") or [])})
    weak = [g for g in grounds if sheet[g]["prov"] == CREDIT]
    if weak:
        return {"disposition": "ON CREDIT", "polarity": "toward F",
                "narrowed": qs, "log": log, "empty": empty,
                "next_check": [f"document {g}" for g in weak
                               if not g.startswith("_lit")], "solved": {}}
    return {"disposition": "REFUTED", "narrowed": qs, "log": log,
            "empty": empty, "next_check": [], "solved": {}}


def _verdict_ledger(qs, quantities):
    """The ledger the VERDICT is read on (MATRIX-DESIGN.md, second stage). The
    solver narrows every quantity — that is the answer, shown under `solved` —
    but a quantity that carried a ground is judged on its ORIGINAL box: a claim
    about a measured value holds for every reading of it, and narrowing it by the
    claim first made `(y >= 3/2) & (x == 1)`, y verified in [1, 2], come back
    EARNED (measured 2026-10-09, live). Only an unknown `?` is a question whose
    answer the claim may narrow."""
    out = {}
    for n, q in qs.items():
        o = quantities.get(n)
        out[n] = o if (o is not None and _is_ground(o)) else q
    return out


def _dependence_fixed(formula, quantities):
    """Comparisons read JOINTLY over a linear system's unknowns as functions of
    its parameters, at the corners, where that is exact (MATRIX-DESIGN.md):
    {comparison text: (verdict, pedigree, used)} for judge_sheet_claim."""
    Q = {n: dict(q) for n, q in quantities.items()}
    try:
        core, atoms = extract_comparisons(formula, Q)
    except Exception:
        return {}
    committed = _committed_atoms(core)
    catoms = {k: v for k, v in atoms.items() if k in committed}

    def unknown(q):
        return q["lo"] == -INF and q["hi"] == INF

    pc = _param_corners(Q, catoms, rhs_only_ok=True, is_unknown=unknown)
    if pc["reason"] is not None or not (pc["corners"] or pc.get("affine")):
        return {}
    U, P = set(pc["unknowns"]), set(pc["params"])
    if any(Q[u].get("discrete") or Q[u].get("sample") for u in U):
        return {}                         # a lattice answer is not read at corners
    if any(p not in quantities for p in P):
        # an interval LITERAL in the claim (`x == [3,4]`, as to_book writes a
        # bound) says where a value lies — membership, not a measured quantity
        # that must hold at every reading; it is no parameter of a system
        return {}
    ped_rows = {n for n in pc["contributors"] if n in Q and not unknown(Q[n])
                and Q[n]["prov"] == CREDIT}
    fixed = {}
    for chunk in pc["rows"]:
        fixed[chunk] = ("T", set(ped_rows), set(pc["contributors"]))
    for kind, e1, e2, chunk in atoms.values():
        if chunk in fixed:
            continue
        keys, seen = {}, set()
        try:
            terms, _ = _mlin(("sub", e1, e2), Q, [0], keys, seen)
        except (_NotLinear, _NoReadings, KeyError):
            continue
        names = set(keys.values())
        if not (names & U) or not names <= (U | P):
            continue
        ok = True
        for mono, coef in terms.items():
            if coef == 0:
                continue
            nm = [keys[k] for k in mono]
            unk = [x for x in nm if x in U]
            par = [x for x in nm if x in P]
            if len(unk) > 1 or (unk and par) or (par and pc["in_A"]):
                ok = False                # not linear-fractional per parameter: separate reading
                break
        if not ok:
            continue
        if pc.get("affine") and any(len(m) > 1 for m in terms if terms[m] != 0):
            continue                      # a product of parameters: not affine — read separately
        if pc.get("affine"):
            # the comparison's left side minus right side is AFFINE in the parameters: its exact range decides
            g0, gc = Fraction(0), {}
            for mono, coef in terms.items():
                nm = [keys[k] for k in mono]
                if not nm:
                    g0 += coef
                elif nm[0] in U:
                    c0u, cu = pc["affine"][nm[0]]
                    g0 += coef * c0u
                    for pp, cc in cu.items():
                        gc[pp] = gc.get(pp, Fraction(0)) + coef * cc
                else:
                    gc[nm[0]] = gc.get(nm[0], Fraction(0)) + coef
            glo, ghi = affine_range(g0, gc, {p: (Q[p]["lo"], Q[p]["hi"]) for p in gc})
            vals = [glo, ghi]
        else:
            vals = []
        for at, x in ([] if pc.get("affine") else pc["corners"]):
            env = dict(at)
            env.update(x)
            g = Fraction(0)
            for mono, coef in terms.items():
                t = coef
                for k in mono:
                    t *= env[keys[k]]
                g += t
            vals.append(g)
        if kind == "le":
            v = "T" if all(g <= 0 for g in vals) else "F" if all(g > 0 for g in vals) else "Z"
        elif kind == "lt":
            v = "T" if all(g < 0 for g in vals) else "F" if all(g >= 0 for g in vals) else "Z"
        else:
            v = ("T" if all(g == 0 for g in vals) else
                 "F" if all(g > 0 for g in vals) or all(g < 0 for g in vals) else "Z")
        ped = set(ped_rows) | {n for n in seen if n in Q and not unknown(Q[n])
                               and Q[n]["prov"] == CREDIT}
        fixed[chunk] = (v, ped, set(pc["contributors"]) | set(seen))
    return fixed


def _root_value(w):
    """the claim's VALUE (the kernel's verdict, T or F) in the world of one root; None where no judge was asked"""
    return (w.get("core") or {}).get("verdict") or w.get("verdict")


def _root_standing(rq, w, some_root_holds):
    """What one root of an unknown is, as an answer to the claim: -> {"root", "verdict", "disposition", "answer"}.
    answer: "now" (the claim's value is T under it), "no" (refuted), or a sentence for a root that is neither."""
    d, v = w["disposition"], _root_value(w)
    exact = rq.get("exact")
    root = str(exact) if exact is not None else (fmt(rq["lo"]) if rq["lo"] == rq["hi"] else f"[{fmt(rq['lo'])}, {fmt(rq['hi'])}]")
    if d == "REFUTED":
        answer = "no"
    elif v == "T":
        answer = "now"
    elif d == "UNEARNED, CLASSICALLY FALSE":
        answer = "not an answer in classical logic, not refuted in ZTL (false in every cleaning, if the dirty grounds are stable)"
    elif d == "UNEARNED, CLASSICALLY TRUE":
        answer = "an answer in classical logic, not earned in ZTL (true in every cleaning, if the dirty grounds are stable)"
    else:
        turns = [c for c in (w.get("next_check") or []) if not c.split(" ", 1)[-1].startswith("_lit")]
        answer = "not settled: it turns on " + (", ".join(turns) if turns else "dirty grounds")
    return {"root": root, "verdict": v, "disposition": d, "answer": answer}


def solve_claim(formula, quantities, marks):
    """Narrow first, then judge on the narrowed ledger — and say, for every
    answer the narrowing produced, what it is worth and what would fix it.

    A solved value is not a number: it is a number with a warranty and a
    cure. `x = 5 ON CREDIT, document total` is a different object from
    `x = 5 EARNED`, and the difference is the only thing an auditor is
    paid to look at."""
    qs, log = narrow(quantities, formula)
    sheet = dict(quantities)
    dependence = _dependence_fixed(formula, quantities)
    for k, v in qs.items():            # with the claim's literal intervals
        sheet.setdefault(k, v)
    empty = [n for n, q in qs.items() if q.get("empty")]
    if empty:
        return _no_solution(qs, log, empty, sheet)
    # TWO ROOTS ARE TWO ANSWERS («корня-то два», 2026-09-24). Judge the claim
    # once per root: a root that makes it false is not an answer and goes;
    # if none is left the claim is refuted; the disposition of the rest is
    # the weakest of theirs, so EARNED means earned for every root kept.
    kept_roots, standing = {}, {}
    multi = [n for n, q in qs.items() if len(q.get("roots") or []) > 1]
    if len(multi) == 1:
        name = multi[0]
        worlds = []
        for rq in qs[name]["roots"]:
            qs1 = dict(qs)
            qs1[name] = rq
            # a name that DEPENDS on the root (area = s*s) follows it: narrow
            # again inside the world, or it stays a box and the claim OPEN
            qs1, _ = narrow(qs1, formula, orig=sheet)
            e1 = [n for n, q1 in qs1.items() if q1.get("empty")]
            if e1:
                worlds.append((rq, _no_solution(qs1, [], e1, sheet), qs1))
                continue
            worlds.append((rq, judge_sheet_claim(formula, _verdict_ledger(qs1, sheet), marks,
                                                 fixed=dependence), qs1))
        alive_w = [w3 for w3 in worlds if w3[1]["disposition"] != "REFUTED"]
        if not alive_w:
            log.append(f"{name}: no root makes the whole claim true")
            return {"disposition": "REFUTED", "narrowed": qs, "log": log,
                    "empty": [name], "next_check": [], "solved": {}}
        # A ROOT IS AN ANSWER WHERE THE CLAIM'S VALUE IS T UNDER IT (2026-11-27, the curator, on
        # (x*x == 4) & ((x > 0) | p) with p dirty: «при −2, это (T) ∧ (F ∨ p) — отсюда (T) ∧ (F) — и получаем F»;
        # «p грязное — стремит значение к F»). Until then every root that was not REFUTED was kept and the
        # disposition was "the weakest", with UNEARNED, CLASSICALLY FALSE outside the scale: `odd[0]` gave the whole claim the
        # verdict of ONE root - MEASURED: (x*x == 4) & ((x > 0) | (p & ~p)) came back REFUTED IF STABLE (now UNEARNED, CLASSICALLY FALSE) although
        # x = 2 earns it read by read; and the same claim with `| p` came back OPEN.
        # Now: the roots under which the value is T are the answers, and the disposition is the weakest of THEIRS.
        # A root whose value is F and that is not refuted is NOT an answer and is NOT lost: `roots_standing` says
        # what it is (not now - it turns on a dirty ground; not if stable; an answer if stable). Only when no root
        # holds now does the disposition speak of the others: OPEN if one of them is open, else UNEARNED, CLASSICALLY TRUE if
        # one would hold in every cleaning, else (all of them false in every cleaning) UNEARNED, CLASSICALLY FALSE.
        holds_w = [w3 for w3 in alive_w if _root_value(w3[1]) == "T"]
        kept_w = holds_w or alive_w
        standing = {name: [_root_standing(rq, w, bool(holds_w)) for rq, w, _ in worlds]}
        for st_ in standing[name]:
            if st_["answer"] not in ("now", "no"):
                log.append(f"{name}: the root {st_['root']} is not an answer now ({st_['disposition']}): {st_['answer']}")
        alive_w = kept_w
        alive = [(rq, w) for rq, w, _ in alive_w]
        if len(alive) == 1:
            qs[name] = alive[0][0]
            for other, q1 in alive_w[0][2].items():
                if other != name and q1["lo"] == q1["hi"] != qs[other]["lo"]:
                    qs[other] = q1           # it followed the one root left
        else:
            # a name pinned in every world follows its root: area = 4 or 9,
            # never the box [4, 9] that would say 6 is possible
            for other in qs:
                if other == name:
                    continue
                vals = [w3[2][other] for w3 in alive_w]
                if all(v["lo"] == v["hi"] for v in vals):
                    if len({v["lo"] for v in vals}) == 1:
                        qs[other] = vals[0]
                    else:
                        kept_roots[other] = vals
                        g = set().union(*(set(v.get("grounds") or []) for v in vals))
                        qs[other] = qty(min(v["lo"] for v in vals),
                                        max(v["hi"] for v in vals),
                                        _prov_of(g, sheet),
                                        ("derived:" + ",".join(sorted(g))) if g else None,
                                        discrete=qs[other]["discrete"],
                                        unit=qs[other]["unit"], sample=False)
                        qs[other]["grounds"] = sorted(g)
            # UNEARNED, CLASSICALLY TRUE sits between EARNED and ON CREDIT (2026-10-31; the
            # judge gained it 2026-10-29). UNEARNED, CLASSICALLY FALSE is left out on
            # purpose: a root that is false-if-stable beside a root that is true
            # is not "weaker" on one scale — it stays with `odd`, as before
            # (the roots kept: those that hold now - EARNED, ON CREDIT - or, when none does, the ones not refuted;
            # a UNEARNED, CLASSICALLY FALSE root beside a ranked one is gone if stable and does not weigh on the ranked one)
            rank = {"EARNED": 4, "UNEARNED, CLASSICALLY TRUE": 3, "ON CREDIT": 2, "OPEN": 1}
            ranked = [w for _, w in alive if w["disposition"] in rank]
            r = min(ranked, key=lambda w: rank[w["disposition"]]) if ranked else alive[0][1]
            kept_roots[name] = [rq for rq, _ in alive]
    if not kept_roots:
        r = judge_sheet_claim(formula, _verdict_ledger(qs, sheet), marks, fixed=dependence)
    r["narrowed"], r["log"] = qs, log
    if standing:
        r["roots_standing"] = standing
    solved, cures = {}, list(r["next_check"])
    # a literal of the claim (`_lit`, which the judge's own reading may add
    # again as `_lit2`) is not an answer: until 2026-09-24 looking it up here
    # crashed every claim with an interval literal and x = ?, E_UNREADABLE
    derived = {n for n, q in qs.items() if n in quantities
               and (quantities[n]["lo"], quantities[n]["hi"]) != (q["lo"], q["hi"])}
    # a cure must be addressed to someone who can act on it. Nobody can
    # document or measure the ANSWER: line3 is what the sheet is asking
    # for, not a source. Cures naming a derived quantity are dropped, and
    # the one thing worth saying about it — that it is still a box — is
    # said once, below.
    cures = [c for c in cures
             if c.split(" ", 1)[-1] not in derived
             and not c.split(" ", 1)[-1].startswith("_lit")]
    for name, q in sorted(qs.items()):
        if name not in quantities:
            continue                          # a literal of the claim, not asked for
        before = quantities[name]
        if (before["lo"], before["hi"]) == (q["lo"], q["hi"]):
            continue                          # this one was not narrowed
        pinned = q["lo"] == q["hi"]
        # who paid for it: the grounds the derivation recorded, transitively
        sources = sorted(q.get("grounds") or [])
        # a literal is declared, so it rides credit, but nobody can document
        # it: the cure is addressed only to rows of the sheet
        weak = [c for c in sources if c in quantities and sheet[c]["prov"] == CREDIT]
        solved[name] = {"lo": q["lo"], "hi": q["hi"], "pinned": pinned,
                        "prov": q["prov"], "from": sources, "weak": weak}
        roots = kept_roots.get(name) or ([q] if q.get("root") else [])
        if roots:
            solved[name]["roots"] = [(k["lo"], k["hi"]) for k in roots]
            solved[name]["roots_exact"] = [str(k["exact"]) if k.get("exact") is not None
                                           else None for k in roots]
        for c in weak:
            if f"document {c}" not in cures:
                cures.append(f"document {c}")
        if not pinned and not roots:
            # an irrational root is an enclosure of one exact number: no
            # measurement narrows it further, so no such cure is offered
            cures.append(f"narrow {name} further (still a box)")
    seen = set()
    r["solved"] = solved
    # nobody can document a value the equations derived, nor an unknown the
    # question asks for: a cure must name a source someone can act on
    r["next_check"] = [c for c in cures
                       if not (c.startswith("document ")
                               and c.split(" ", 1)[1] in derived)
                       and not (c in seen or seen.add(c))]
    return r


# ================================================================ the bench
def _show(qs, names):
    return ", ".join(f"{n} in [{fmt(qs[n]['lo'])}, {fmt(qs[n]['hi'])}]"
                     for n in names)


def sec1_the_school_problems():
    print("-" * 72)
    print("1. THE THINGS A CHILD IS ASKED (and the judge could not do)")
    cases = [
        ("x + x == 10", "x=? int", ["x"]),
        ("apples - 7 == 5", "apples=? int", ["apples"]),
        ("3 * k == 12", "k=? int", ["k"]),
        ("sum(a,b) == 10 & a - b == 2", "a=? int, b=? int", ["a", "b"]),
    ]
    for formula, data, names in cases:
        quantities, marks = parse_quantities(data)
        r = solve_claim(formula, quantities, marks)
        print(f"   {formula:34} -> {_show(r['narrowed'], names)}"
              f"   [{r['disposition']}]")
    q, m = parse_quantities("x=? int")
    assert narrow(q, "x + x == 10")[0]["x"]["lo"] == 5
    q, m = parse_quantities("a=? int, b=? int")
    out, _ = narrow(q, "sum(a,b) == 10 & a - b == 2")
    assert (out["a"]["lo"], out["a"]["hi"]) == (6, 6)
    assert (out["b"]["lo"], out["b"]["hi"]) == (4, 4)
    print("   two unknowns and two constraints: solved by narrowing alone,")
    print("   no algebra, no symbol pushing — the boxes squeeze each other.")


def sec2_the_type_finishes_it():
    print("-" * 72)
    print("2. THE TYPE DOES THE LAST MILE")
    q, m = parse_quantities("k=? int, sweets=8 earned:cheque, kids=3 earned:cheque")
    r = solve_claim("k * kids == sweets", q, m)
    print(f"   'she shared 8 sweets equally among 3': {r['disposition']}"
          f"   {r.get('empty') and 'empty box for ' + str(r['empty']) or ''}")
    assert r["disposition"] == "REFUTED" and r["empty"] == ["k"]
    q2, m2 = parse_quantities("k=? frac3, sweets=8 earned:cheque, "
                              "kids=3 earned:cheque")
    r2 = solve_claim("k * kids == sweets", q2, m2)
    print(f"   the same with thirds allowed: "
          f"k in [{fmt(r2['narrowed']['k']['lo'])}, "
          f"{fmt(r2['narrowed']['k']['hi'])}]   [{r2['disposition']}]")
    assert r2["narrowed"]["k"]["lo"] == Fraction(8, 3)
    print("   an EMPTY box is a refutation, not a failure to converge — and")
    print("   the cure is the one the corpus already names: contest the type.")


def sec3_soundness_measured():
    print("-" * 72)
    print("3. SOUNDNESS, MEASURED RATHER THAN ASSERTED")
    # exhaustive grid: every true solution must survive the narrowing
    grid = range(-4, 5)
    checks = lost = narrowed_cells = 0
    for c in grid:
        for kind, formula in (("eq", f"a + b == {c}"),
                              ("le", f"a + b <= {c}"),
                              ("eq", f"a - b == {c}"),
                              ("eq", f"a + a == {c}")):
            q = {"a": qty(-4, 4, EARNED, "grid", discrete="int"),
                 "b": qty(-4, 4, EARNED, "grid", discrete="int")}
            out, _ = narrow(q, formula)
            for av in grid:
                for bv in grid:
                    ok = {"eq": (lambda: (av + bv == c) if "b" in formula
                                 else (av + av == c)),
                          "le": (lambda: av + bv <= c)}[kind]()
                    if "a - b" in formula:
                        ok = (av - bv == c)
                    if not ok:
                        continue
                    checks += 1
                    inside = (out["a"].get("empty") is None
                              and out["a"]["lo"] <= av <= out["a"]["hi"])
                    if "b" in formula.replace("a + a", ""):
                        inside = inside and (
                            out["b"]["lo"] <= bv <= out["b"]["hi"])
                    if not inside:
                        lost += 1
            narrowed_cells += 1
    print(f"   {narrowed_cells} constraint systems, {checks} true solutions")
    print(f"   solutions dropped by narrowing: {lost}")
    assert lost == 0
    print("   none. The failure mode is the safe one: a box may stay wider")
    print("   than the truth (we lose completeness, and the claim stays")
    print("   OPEN) but a real solution is never thrown away, so a verdict")
    print("   forced after narrowing is as good as one forced before.")


def sec4_the_receipt():
    print("-" * 72)
    print("4. THE ANSWER COMES WITH ITS RECEIPT")
    # the audit case: the total is documented, one line is not
    q, m = parse_quantities(
        "line1=1000 earned:inv-17, line2=2000 earned:inv-18, "
        "line3=? int, total=4500 earned:contract")
    r = solve_claim("sum(line1,line2,line3) == total", q, m)
    l3 = r["narrowed"]["line3"]
    print(f"   the missing line is forced: line3 = {fmt(l3['lo'])}"
          f"   provenance: {l3['prov']}")
    assert l3["lo"] == l3["hi"] == 1500 and l3["prov"] == EARNED
    print(f"   log: {r['log']}")
    # and now with a total nobody documented
    q2, m2 = parse_quantities(
        "line1=1000 earned:inv-17, line2=2000 earned:inv-18, "
        "line3=? int, total=4500 credit")
    r2 = solve_claim("sum(line1,line2,line3) == total", q2, m2)
    l3b = r2["narrowed"]["line3"]
    print(f"   same arithmetic, undocumented total: line3 = "
          f"{fmt(l3b['lo'])}   provenance: {l3b['prov']}")
    assert l3b["lo"] == 1500 and l3b["prov"] == CREDIT
    print("   the value is the same and the warranty is not. A solver that")
    print("   returned only the number would have hidden exactly the thing")
    print("   an auditor is paid to see.")


def sec5_word_problems():
    print("-" * 72)
    print("5. A SHEET OF WORD PROBLEMS, INCLUDING ONES THAT MUST NOT SOLVE")
    sheet = [
        ("Masha had apples, gave 7 away, 5 left",
         "had - 7 == 5", "had=? int"),
        ("three equal boxes hold 12",
         "3 * box == 12", "box=? int"),
        ("two numbers, sum 10, difference 2",
         "sum(a,b) == 10 & a - b == 2", "a=? int, b=? int"),
        ("the change from 1000 for a 743 purchase",
         "paid - price == change",
         "paid=1000 earned:till, price=743 earned:till, change=? int"),
        ("8 sweets shared equally among 3 children",
         "k * kids == sweets",
         "k=? int, sweets=8 earned:cheque, kids=3 earned:cheque"),
        ("a number whose double is odd",
         "2 * n == 7", "n=? int"),
        ("she is older than 10 and younger than 14",
         "age > 10 & age < 14", "age=? int"),
    ]
    for title, formula, data in sheet:
        q, m = parse_quantities(data)
        r = solve_claim(formula, q, m)
        answers = ", ".join(
            f"{n} = {fmt(v['lo'])}" if v["pinned"]
            else f"{n} in [{fmt(v['lo'])}, {fmt(v['hi'])}]"
            for n, v in sorted(r["solved"].items())) or "—"
        print(f"   {title:44} {answers:26} [{r['disposition']}]")
    # the ones that must solve
    q, m = parse_quantities("had=? int")
    assert solve_claim("had - 7 == 5", q, m)["solved"]["had"]["lo"] == 12
    # the one that must NOT: an odd double has no integer solution
    q, m = parse_quantities("n=? int")
    assert solve_claim("2 * n == 7", q, m)["disposition"] == "REFUTED"
    # and the one that must stay a box, honestly
    q, m = parse_quantities("age=? int")
    r = solve_claim("age > 10 & age < 14", q, m)
    assert (r["solved"]["age"]["lo"], r["solved"]["age"]["hi"]) == (11, 13)
    assert not r["solved"]["age"]["pinned"]
    print("   the last three are the point: a double that is odd gets an")
    print("   EMPTY box (refuted, not 'no idea'), and 'older than 10,")
    print("   younger than 14' answers [11, 13] and says so — a box is an")
    print("   answer when a box is the truth.")


def sec6_the_audit_sheet():
    print("-" * 72)
    print("6. THE SAME MACHINE ON AN AUDIT SHEET")
    rows = [
        ("total documented, one line missing",
         "sum(line1,line2,line3) == total",
         "line1=1000 earned:inv-17, line2=2000 earned:inv-18, "
         "line3=? int, total=4500 earned:contract"),
        ("same, but the total is nobody's",
         "sum(line1,line2,line3) == total",
         "line1=1000 earned:inv-17, line2=2000 earned:inv-18, "
         "line3=? int, total=4500 credit"),
        ("the claimed line contradicts the total",
         "sum(line1,line2,line3) == total & line3 == 1600",
         "line1=1000 earned:inv-17, line2=2000 earned:inv-18, "
         "line3=? int, total=4500 earned:contract"),
        ("bounds only: the total is a range",
         "sum(line1,line2,line3) == total",
         "line1=1000 earned:inv-17, line2=2000 earned:inv-18, "
         "line3=? int, total=[4200,4400] earned:contract"),
    ]
    for title, formula, data in rows:
        q, m = parse_quantities(data)
        r = solve_claim(formula, q, m)
        got = r["solved"].get("line3")
        if got is None:
            answer = "— (refuted)"
        elif got["pinned"]:
            answer = f"line3 = {fmt(got['lo'])} [{got['prov']}]"
        else:
            answer = f"line3 in [{fmt(got['lo'])}, {fmt(got['hi'])}]"
        print(f"   {title:38} {answer:34} cure {r['next_check']}")
    q, m = parse_quantities(
        "line1=1000 earned:inv-17, line2=2000 earned:inv-18, "
        "line3=? int, total=4500 credit")
    r = solve_claim("sum(line1,line2,line3) == total", q, m)
    assert r["solved"]["line3"]["prov"] == CREDIT
    assert r["next_check"] == ["document total"]      # not "document line3"
    q2, m2 = parse_quantities(
        "line1=1000 earned:inv-17, line2=2000 earned:inv-18, "
        "line3=? int, total=[4200,4400] earned:contract")
    r2 = solve_claim("sum(line1,line2,line3) == total", q2, m2)
    assert (r2["solved"]["line3"]["lo"], r2["solved"]["line3"]["hi"]) == (1200, 1400)
    print("   the cure is not 'measure line3' — nobody can measure a line")
    print("   that does not exist yet. It is 'document total', naming the")
    print("   quantity whose credit the answer rides on. That is the whole")
    print("   difference between a solver and an auditor.")


if __name__ == "__main__":
    print("=" * 72)
    print("ZNUMSOLVE — narrowing backwards, with receipts")
    print("=" * 72)
    sec1_the_school_problems()
    sec2_the_type_finishes_it()
    sec3_soundness_measured()
    sec4_the_receipt()
    sec5_word_problems()
    sec6_the_audit_sheet()
    print("=" * 72)
    print("ZNUMSOLVE GREEN — the floor now runs backwards as well as")
    print("forwards: constraints narrow their quantities to a fixed point,")
    print("the type finishes the job (an empty box is a refutation), and no")
    print("true solution was dropped on the measured grid. The answer")
    print("carries its provenance, so 'line3 = 1500' and 'line3 = 1500 on")
    print("credit' never look alike.")
