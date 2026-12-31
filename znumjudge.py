# -*- coding: utf-8 -*-
"""
znumjudge — the claims-sheet judge: numeric atoms inside core formulas.

Stage 4 of the ZNUM plan (E37). The instrument reads a claims sheet, lets
comparisons over quantities stand INSIDE propositional formulas, supplies
their T/F/Z verdicts from the numeric floor (znum), and has the UNCHANGED
core (ztljudge) judge the formula. Diagnostics merge both floors:

  disposition   EARNED / ON CREDIT / OPEN / REFUTED / E — the last is the
                fourth corner of the reading-set construction: no admissible
                reading exists, so there is nothing to quantify over and no
                verdict to give (a type with no lattice point, units that do
                not unify). It is the judge's STOP — not a value, not an exception:
                the atom halts, the rest of the sheet is judged. Otherwise:
                core disposition,
                then capped by the numeric provenance axis: NO forced
                verdict rises above ON CREDIT while it rides unearned
                LOAD-BEARING bounds — in either direction, since if truth
                is not taken on credit neither is falsity (a bare number
                is credit, F2). The direction is kept in `polarity`
                ("toward T" / "toward F"), not in a fifth word;
  next_check    one merged list, each entry naming a cure that can
                actually cure (a quantity merely PRESENT in the pedigree
                is no carrier — the probe is widening it to full ignorance
                and seeing whether the verdict survives):
                  measure <quantity>   — interval too wide (numeric Z);
                  stipulate <quantity> — the same, for a quantity declared a
                                         CONVENTION: no fact to measure, a
                                         value is fixed only by declaring one
                                         (2026-11-05, Bertrand's chord);
                  document <quantity>  — bounds unearned AND load-bearing;
                  contest type <q>:<t> — the LATTICE is what forces the
                                         verdict; a type is a formalization
                                         commitment, so no witness helps —
                                         the appeal is against the encoding;
                  verify <atom>        — propositional atom still a mark.

Sheet line format (extends ztljudge's ledger format):

    label :: formula :: quantities and marks

    formula     propositional over comparisons and plain atoms:
                sum(a,b) <= c & deadline_ok
                operators: & | ~ -> ^ =  (the core's own), comparisons:
                <= < >= > ==  over +, -, *, /, sum(...), numbers, quantities
                (a divisor whose interval spans 0 makes the atom Z, §25 echo)
    quantities  name=1000 earned:ref | name=[lo,hi] credit | name=? credit
                (=? means no bounds at all: (-inf, inf)); optional type
                token int | decimalK | fracM (multiples of 1/M: thirds,
                eighths — the lattice no decimal one can say) and an
                optional `sample` token (each occurrence of the name is a
                separate act of measurement; without it the name denotes
                ONE THING and repeated occurrences co-refer, so m - m is 0),
                and an optional `convention` token (the quantity has no value
                to measure until one is declared — a probability over an
                unnamed measure, a unit, a summation method: the cure for its
                width is "stipulate", never "measure"; verdicts are unchanged —
                the token decides only which order is issued. `convention`
                with `sample` is refused: a convention has one value, `sample`
                says each occurrence is its own measurement),
                optional unit token read as EXPONENTS (m2, RUB/m2, km/h:
                m·m unifies with m2, m2·RUB/m2 with RUB, m/m with a bare
                number — but km never with m, since a conversion factor is
                a claim about the world, not arithmetic).
                Numbers are read EXACTLY (0.1 is a
                tenth, 8/3 a third of eight): on floats the lattice
                tightening produced FALSE refutations of honest sums.
                Plain atoms keep ztljudge marks: atom=T / atom=F

Run:  python3 znumjudge.py     (the riding sheet: our own live claims)
"""
import math
import os
import re
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, _HERE)

from ztljudge import judge, side, classical_only                                  # noqa: E402
import zfunc as _zfunc                                     # noqa: E402
from znum import Integrand, names_in                       # noqa: E402
from znum import (EARNED, CREDIT, INF, qty, compare, num,   # noqa: E402
                  typename, type_bearing, _degrade)


# ------------------------------------------------------------ sheet parsing
_VAL = r"-?\d+(?:\.\d+)?(?:/\d+)?"      # 5, 0.75, 8/3 — read exactly
# `inf` is admissible as a bound on either side and as a point value: an
# unlimited capacity is a legitimate declaration, not a syntax error
# (needed the moment a sheet had to say "lifts any weight whatsoever").
# A STRICT BOUND (zgap, 2026-11-24): `(` or `)` excludes that end — `x=(0,inf]` reads x > 0, a witnessed gap.
_QTY = re.compile(
    rf"^(?P<name>\w+)=(?:(?P<lb>[\[(])(?P<lo>{_VAL}|-inf|inf),(?P<hi>{_VAL}|inf|-inf)(?P<rb>[\])])"
    rf"|(?P<point>{_VAL}|-inf|inf)|(?P<unk>\?))$")
_CMP = re.compile(r"(<=|>=|==|!=|<|>)")


from zgap import gap as _gap               # noqa: E402


def _num(s):
    """Sheet numbers are EXACT: '0.10' is a tenth, '8/3' is a third of
    eight — never the binary float that happens to be nearby."""
    if s == "-inf":
        return -INF
    if s == "inf":
        return INF
    return num(s)


def parse_quantities(text):
    """'a=1000 earned:inv-1, b=[1,5] credit, c=? credit, ok=T' →
    (quantities, propositional marks)."""
    quantities, marks = {}, {}
    parts, depth, cur = [], 0, ""
    for c in text:                       # split on commas outside brackets
        if c in "[(":
            depth += 1
        elif c in "])":
            depth -= 1
        if c == "," and depth == 0:
            parts.append(cur); cur = ""
        else:
            cur += c
    parts.append(cur)
    for part in filter(None, (p.strip() for p in parts)):
        m = _QTY.match(part.split()[0]) if part.split() else None
        if m and (m.group("lo") or m.group("point") or m.group("unk")):
            if m.group("unk"):
                lo, hi = -INF, INF
            elif m.group("point") is not None:
                lo = hi = _num(m.group("point"))
            else:
                lo, hi = _num(m.group("lo")), _num(m.group("hi"))
                if m.group("lb") == "(":
                    lo = _gap(lo)
                if m.group("rb") == ")":
                    hi = _gap(hi)
            # trailing tokens: discreteness | provenance | unit (free order)
            prov, wit, discrete, unit, sample = CREDIT, None, None, None, False
            convention = False
            for tok in part.split()[1:]:
                if tok == "int":
                    discrete = "int"
                elif re.match(r"^decimal\d{1,2}$", tok) and int(tok[7:]) <= 30:
                    discrete = ("decimal", int(tok[7:]))
                elif re.match(r"^frac\d{1,9}$", tok):
                    discrete = ("frac", int(tok[4:]))
                elif tok.startswith("earned"):
                    prov = EARNED
                    _, _, w = tok.partition(":")
                    wit = w or None
                elif tok == "credit":
                    prov = CREDIT
                elif tok == "sample":
                    sample = True          # each occurrence is its own act
                elif tok == "convention":
                    convention = True      # no fact to measure: a value is declared
                else:
                    unit = tok
            if convention and sample:
                raise ValueError(f"{m.group('name')}: 'convention' and 'sample' cannot both hold — a convention has "
                                 f"one value, 'sample' makes each occurrence its own measurement")
            quantities[m.group("name")] = qty(lo, hi, prov, wit,
                                              discrete=discrete, unit=unit,
                                              sample=sample)
            quantities[m.group("name")]["convention"] = convention
        else:
            name, _, val = part.partition("=")
            if val.strip().upper() in ("T", "F", "Z"):
                marks[name.strip()] = val.strip().upper()
            else:
                raise ValueError(f"cannot parse sheet entry: {part!r}")
    return quantities, marks


def _closes_last(s, i):
    """Does the parenthesis at s[i] close at the very end of s?"""
    depth = 0
    for j in range(i, len(s)):
        depth += {"(": 1, ")": -1}.get(s[j], 0)
        if depth == 0:
            return j == len(s) - 1
    return False


def _split_top(inner):
    """Split at the commas outside every bracket."""
    parts, depth, start = [], 0, 0
    for i, c in enumerate(inner):
        if c in "([":
            depth += 1
        elif c in ")]":
            depth -= 1
        elif c == "," and depth == 0:
            parts.append(inner[start:i])
            start = i + 1
    parts.append(inner[start:])
    return parts


def _inner_integrals(e):
    """Every integral node inside e (not into an integrand — those are the inner node's own business)."""
    if not isinstance(e, tuple) or not e:
        return []
    if e[0] == "integral":
        return [e] + [n for a in e[2:] for n in _inner_integrals(a)]
    return [n for a in (e[1] if e[0] == "sum" else e[1:]) for n in _inner_integrals(a)]


def _holds_integral(e):
    return isinstance(e, tuple) and bool(e) and (e[0] == "integral" or any(
        _holds_integral(a) for a in (e[1] if e[0] == "sum" else e[1:])))


def _parse_arith(s, quantities):
    """A tiny arithmetic reader for one comparison side: numbers,
    quantities, + - * /, sum(...) and sqrt(...). Returns a znum expression."""
    s = s.strip()
    m = re.match(r"^sum\((?P<args>[^)]*)\)$", s)
    if m:
        return ("sum", [_parse_arith(a, quantities)
                        for a in m.group("args").split(",")])
    _TAG = {"+": "add", "-": "sub", "*": "mul", "/": "div"}
    for level in (("+",), ("-",), ("*", "/")):   # * and / share one tier
        depth = 0
        for i in range(len(s) - 1, 0, -1):      # rightmost, outside parens
            c = s[i]
            # brackets group too: `[-1,1]` is ONE interval literal and its
            # minus is a sign, not a subtraction. Counting only `(` `)` split
            # it at that minus, so ZFL refused every interval with a negative
            # bound (E_UNREADABLE on "[-1,1]"; found 2026-09-24 in the audit).
            if c in ")]":
                depth += 1
            elif c in "([":
                depth -= 1
            elif c in level and depth == 0 and not (c == "*" and "*" in (s[i - 1], s[i + 1:i + 2])):
                # (a `*` of `**` is not a product: the power is read below, after the sign)
                # A SIGN, NOT AN OPERATOR: a `+`/`-` right after another operator or an opening paren is the sign of
                # its operand (`x0 - -19`, `a * -b`, as Python's ast.unparse writes them). Splitting there left an
                # empty side — "malformed arithmetic: ''" (found 2026-10-13 by the ztl-stand soundness audit, seven
                # fuzz bricks); the split moves on to the operator before it.
                if c in "+-" and s[:i].rstrip()[-1:] in ("", "+", "-", "*", "/", "(", "[", ","):
                    continue
                return (_TAG[c], _parse_arith(s[:i], quantities),
                        _parse_arith(s[i + 1:], quantities))
    # SQUARE ROOT, AS A CALL: `sqrt(expr)`. znum has evaluated ("sqrt", e)
    # since e4cab4e (2026-09-21), but no reader produced that node, so the
    # root was reachable from Python only: `sqrt(a) > 1.41` died here as
    # "malformed arithmetic" and in ZFL as a row nobody declared (found
    # 2026-09-24, on the curator's "we added the square root to ZTL").
    # Checked AFTER the binary split, so `sqrt(a) + sqrt(b)` is two calls,
    # and only when the parenthesis opened by `sqrt(` is the one that ends.
    if s.startswith("sqrt(") and s.endswith(")") and _closes_last(s, 4):
        return ("sqrt", _parse_arith(s[5:-1], quantities))
    # FUNCTIONS (zfunc, 2026-10-10): exp ln log10 atan tan with one argument (sin cos since 2026-10-13), pow min max
    # with two, split at the top-level comma. Same rule as sqrt: only when the parenthesis
    # the name opens is the one that ends the text.
    # A DEFINITE INTEGRAL (2026-10-20, the curator's "интегралы и прочее" into ZFL): integral(f, x, a, b) — f read
    # in the variable x, which is NOT a quantity of the sheet (it may not shadow one); a and b are ordinary sides
    # (numbers, quantities, intervals: limits that move). The node keeps f opaque (znum.Integrand) so the walkers
    # that collect names never meet x; f's other names ride as the node's own arguments after the limits.
    if s.startswith("integral(") and s.endswith(")") and _closes_last(s, 8):
        parts = _split_top(s[9:-1])
        if len(parts) != 4:
            raise ValueError(f"integral takes 4 arguments, integral(f, x, a, b), got {len(parts)}: {s!r}")
        x = parts[1].strip()
        if not re.match(r"^[A-Za-z_][A-Za-z_0-9]*$", x):
            raise ValueError(f"integral: the variable of integration must be a plain name, not {x!r}")
        if x in quantities:
            raise ValueError(f"integral: the variable of integration {x!r} is already a quantity of the sheet "
                             f"— give it a letter of its own")
        q2 = dict(quantities)
        q2[x] = qty(0, 0, CREDIT, None)
        f = _parse_arith(parts[0], q2)
        for k, v in q2.items():                 # interval literals inside f join the sheet as usual
            if k != x and k not in quantities:
                quantities[k] = v
        # A NESTED integral (2026-11-09): read when every inner integral's LIMITS are free of this variable — on an
        # outer piece the inner one is read with x as a parameter of the box (zintegral reads parameters already),
        # and its derivative in x is the integral of the derivative (zcertify.derivative). Limits that move with x
        # (Leibniz's boundary terms) are not read yet.
        for inner in _inner_integrals(f):
            if x in names_in(inner[2]) or x in names_in(inner[3]):
                raise ValueError(f"integral: an inner integral whose limits move with {x!r} is not read (yet) — "
                                 f"its limits must be free of the outer variable")
        a = _parse_arith(parts[2], quantities)
        b = _parse_arith(parts[3], quantities)
        params = tuple(sorted(n for n in names_in(f) if n != x and n in quantities))
        return ("integral", Integrand(f, x), a, b, *params)
    # PI: zfunc's proved bracket of pi, an EARNED constant (a sheet's own row named `pi` wins).
    if s == "pi" and "pi" not in quantities:
        if "_pi" not in quantities:
            quantities["_pi"] = qty(_zfunc.PI[0], _zfunc.PI[1], EARNED, "zfunc.PI: a proved bracket of pi")
        return "_pi"
    m = re.match(r"^(exp|ln|log10|atan|tan|sin|cos|pow|min|max|ifpos_d|ifpos|besselj0|besselj1|berp|beip|ber|bei|idiv|mod|dvd|fact|choose|gcd|lcm|fib|totient|isprime|floor|ceil)\(", s)
    if m and s.endswith(")") and _closes_last(s, len(m.group(1))):
        inner = s[len(m.group(1)) + 1:-1]
        parts, depth, start = [], 0, 0
        for i, c in enumerate(inner):
            if c in "([":
                depth += 1
            elif c in ")]":
                depth -= 1
            elif c == "," and depth == 0:
                parts.append(inner[start:i])
                start = i + 1
        parts.append(inner[start:])
        want = 2 if m.group(1) in ("pow", "min", "max", "idiv", "mod", "dvd", "choose", "gcd", "lcm") else (3 if m.group(1).startswith("ifpos") else 1)
        if len(parts) != want:
            raise ValueError(f"{m.group(1)} takes {want} argument(s), got {len(parts)}: {s!r}")
        return (m.group(1), *[_parse_arith(x, quantities) for x in parts])
    # AN INTEGER POWER, `x**n` (2026-11-24, with the strict bound; `^` stays the core's XOR): n a literal integer,
    # read as the product it abbreviates — VR's vpow is repeated multiplication — so x**2 - 2*x + 1 is the polynomial
    # the exact readers already hold (one name, one number) and not exp(2 ln x). n = 0 is 1, n < 0 is 1 / x**|n|.
    # Split at the FIRST top-level `**`; the exponent must be a literal (2**3**2 is refused, not guessed). Read BEFORE the parentheses are stripped —
    # `(x)**(2)` starts and ends with one — and AFTER a leading sign, which the unary rule below takes first.
    depth = 0
    for i in range(len(s) - 1 if not s.startswith(("-", "+")) else 0):   # a leading sign first: -x**2 = -(x²)
        c = s[i]
        if c in "([":
            depth += 1
        elif c in ")]":
            depth -= 1
        elif depth == 0 and s[i:i + 2] == "**":
            base, ex = s[:i], s[i + 2:].strip()
            ex = ex[1:-1].strip() if ex.startswith("(") and ex.endswith(")") and _closes_last(ex, 0) else ex
            if not re.match(r"^-?\d+$", ex):
                raise ValueError(f"a power x**n takes a literal integer n (got {ex!r}); a real exponent is pow(x, y)")
            n = int(ex)
            if abs(n) > POW_MAX_EXPONENT:
                raise ValueError(f"x**{n}: the exponent is capped at {POW_MAX_EXPONENT} (the product is written out)")
            b = _parse_arith(base, quantities)
            if n == 0:
                return _num("1")
            e = b
            for _ in range(abs(n) - 1):
                e = ("mul", e, b)
            return e if n > 0 else ("div", _num("1"), e)
    if s.startswith("(") and s.endswith(")"):
        return _parse_arith(s[1:-1], quantities)
    # UNARY SIGN. The binary split above starts at index 1, so a leading
    # `-` is never a split point and `-x + 20` died with "malformed
    # arithmetic" — found 2026-08-13 by the curator asking the studio to
    # solve `x - 200 = -x + 20`, an equation that does have an answer.
    # `20 - x` had always worked, which is why nothing caught it: the
    # missing case is the sign that opens an expression, not the operator.
    if s.startswith("-"):
        return ("sub", _num("0"), _parse_arith(s[1:], quantities))
    if s.startswith("+"):
        return _parse_arith(s[1:], quantities)
    if re.match(rf"^{_VAL}$", s):
        return _num(s)
    # INTERVAL LITERAL. `to_book` writes `name == [3,4]` for an interval
    # cell — the spec calls the interval a lawful value — and this reader
    # refused its own generator's output (found 2026-08-27: a valid book
    # chapter crashed `run`, breaking that function's stated invariant).
    # A literal interval is DECLARED, not earned, so it enters as a fresh
    # synthetic quantity on CREDIT and takes the ordinary interval path.
    m = re.match(rf"^\[({_VAL}|-inf),({_VAL}|inf)\]$", s)
    if m:
        i = 1
        while f"_lit{i}" in quantities:
            i += 1
        name = f"_lit{i}"
        quantities[name] = qty(_num(m.group(1)), _num(m.group(2)),
                               CREDIT, None)
        return name
    if s in quantities:
        return s
    raise ValueError(f"unknown quantity or malformed arithmetic: {s!r}")


POW_MAX_EXPONENT = 64

_KINDMAP = {"<=": ("le", False), "<": ("lt", False), "==": ("eq", False), "!=": ("eq", False),
            ">=": ("le", True), ">": ("lt", True)}


def _trim_parens(s, lo, hi):
    """Shrink [lo, hi) until it is a comparison and nothing but one: give
    back a ')' whose '(' lies outside, a '(' whose ')' lies outside, and
    a matched pair that merely WRAPS the comparison (the core keeps those
    parentheses and reads ' nc1 ' in their place)."""
    while lo < hi:
        chunk = s[lo:hi]
        if chunk[0].isspace():
            lo += 1
            continue
        if chunk[-1].isspace():
            hi -= 1
            continue
        bal, low = 0, 0
        for c in chunk:
            bal += (c == "(") - (c == ")")
            low = min(low, bal)
        if low < 0:                       # ')' with its opener outside
            hi = s.rindex(")", lo, hi)
            continue
        if bal > 0:                       # '(' with its closer outside
            lo = s.index("(", lo, hi) + 1
            continue
        if chunk[0] == "(" and chunk[-1] == ")":
            inner, wraps = 0, True        # do the two actually match?
            for k, c in enumerate(chunk[:-1]):
                inner += (c == "(") - (c == ")")
                if inner == 0 and k:
                    wraps = False
                    break
            if wraps:
                lo, hi = lo + 1, hi - 1
                continue
        break
    return lo, hi


def extract_comparisons(formula, quantities, parse=True):
    """Replace each comparison in the formula with a fresh atom nc<i>;
    return (core_formula, {atom: (kind, e1, e2, chunk)}).

    `parse=False` finds the comparisons and leaves their sides unread
    (e1 = e2 = None): the validator asks only WHERE they are, and reading
    the sides is the recursive part (0.5 s on a 2040-factor claim,
    measured 2026-09-24), which the run does anyway."""
    # the implication arrow contains '>', which is NOT a comparison:
    # normalize '->' to the core's unicode arrow before extraction
    # (bug found by the curator's question "if 4 > 3 then 5 > 3?")
    # `a != b` / `a ≠ b` (2026-11-24): NOT (a == b) — on exact readings, apart from (VR's rapart). Read as the core's
    # negation of the `==` atom, the path `~(a == b)` already took (it does not narrow, it only asks).
    atoms, out, i = {}, formula.replace("->", "→").replace("≠", "!="), 0
    # a comparison = maximal operator-free chunk containing a _CMP sign
    # `[` `]` belong to the comparison too: `x == [3,4]` is lawful (the
    # interval is a spec-blessed value and `to_book` emits it), but the
    # old class cut the chunk at `[`, handing `_parse_arith` an empty
    # right side — the '' crash of 2026-08-27.
    pattern = re.compile(
        r"[\w.+\-*/\s(),\[\]]+?(?:<=|>=|==|!=|<|>)[\w.+\-*/\s(),\[\]]+")
    while True:
        m = pattern.search(out)
        if not m:
            return out, atoms
        # the chunk may have swallowed parentheses that belong to the
        # FORMULA, not to the comparison — '~(a == b)', '(x > 10) ^ ok'
        # were unparseable until this trim (found 2026-08-11 by riding
        # invented claims against predicted verdicts)
        lo, hi = _trim_parens(out, m.start(), m.end())
        chunk = out[lo:hi].strip()
        found = _CMP.search(chunk)
        if found is None:
            # A PARENTHESIS ACROSS A SIDE: `eq0 == (x*x - 2*x + 5 == 0)` nests
            # a comparison in a comparison, `(p & x) == 3` puts a logical part
            # inside a side; the trim above then cuts the sign away. Until
            # 2026-09-24 this died as AttributeError, and "'NoneType' object
            # has no attribute 'group'" is what the person, and the
            # translator's repair turn, were told (MEASURED on a live model's
            # document that day). The refusal is the same; now it says what.
            raise ValueError(
                f"cannot read the comparison in {m.group(0).strip()!r}: a side "
                f"of it is not arithmetic (a comparison inside a comparison, or "
                f"a logical part inside a side). `==` compares numbers; relate "
                f"statements with <->, and let each comparison stand on its "
                f"own: `(x*x - 2*x + 5 == 0) & p`")
        sign = found.group(0)
        left, right = chunk.split(sign, 1)
        kind, swap = _KINDMAP[sign]
        e1, e2 = ((_parse_arith(left, quantities), _parse_arith(right, quantities))
                  if parse else (None, None))
        if swap:
            e1, e2 = e2, e1
        i += 1
        name = f"nc{i}"
        atoms[name] = (kind, e1, e2, chunk)
        out = out[:lo] + (f" (~{name}) " if sign == "!=" else f" {name} ") + out[hi:]


# ----------------------------------------------------------------- judging
import znumjoint   # comparisons that share quantities, read together (2026-12-17)
import znumjointsearch   # the same reading past znumjoint's cap, by search with checked evidence (2026-12-24)


def judge_sheet_claim(formula, quantities, marks, fixed=None):
    """Judge one mixed claim. Numeric floor supplies comparison atoms;
    the unchanged core judges the formula; the provenance axis caps the
    disposition; next_check merges the cures of both floors.

    `fixed` (from znumsolve, 2026-10-09): {comparison text: (verdict, pedigree,
    used)} for comparisons the solver has read JOINTLY — over a linear system's
    unknowns as functions of its parameters, at the corners where that is exact.
    Every other comparison is read here as before."""
    core_formula, natoms = extract_comparisons(formula, quantities)
    marking, numeric = dict(marks), {}
    for name, (kind, e1, e2, chunk) in natoms.items():
        if fixed and chunk in fixed:
            v, ped, used = fixed[chunk]
            why = None
        else:
            v, ped, used, why = compare(kind, e1, e2, quantities)
        if v == "E":
            # THE FOURTH CORNER (2026-08-12): no admissible reading, so
            # this atom cannot be judged at all — and a claim resting on an
            # unjudgeable atom is not OPEN, not REFUTED, it is UNJUDGEABLE.
            # The judge stops here and says what to repair; every other
            # claim on the sheet is untouched, which is the whole point of
            # keeping E a stop the judge reports rather than an exception.
            return {"formula": formula, "core_formula": core_formula.strip(),
                    "numeric_atoms": {name: {"comparison": chunk,
                                             "verdict": "E", "why": why,
                                             "pedigree": [],
                                             "used": sorted(used)}},
                    # ATTRIBUTE PRECISELY. An empty domain names its own
                    # quantity, and that one is the culprit. A unit
                    # mismatch has no single culprit — neither declaration
                    # is wrong alone, the PAIRING is — so it is recorded
                    # as a pair and never charged to one signature. Blaming
                    # a quantity for standing next to a broken one is the
                    # same unpaid verdict this whole corpus is against.
                    **_attribute(why, used, quantities),
                    "core": None, "disposition": "E", "polarity": None,
                    "why": why, "credit_quantities": [], "bearing_credit": [],
                    "next_check": [f"repair the claim: {why}"]}
        marking[name] = v
        numeric[name] = {"comparison": chunk, "verdict": v,
                         "pedigree": sorted(ped), "used": sorted(used)}
        if v == "Z" and isinstance(why, str) and why.startswith("ZERO-DIVISOR: "):
            numeric[name]["no_subject"] = why[len("ZERO-DIVISOR: "):]
        if v == "Z" and isinstance(why, str) and why.startswith("FLOOR LIMIT: "):
            numeric[name]["floor_limit"] = why[len("FLOOR LIMIT: "):]
    core = judge(core_formula, marking)
    # COMPARISONS THAT SHARE QUANTITIES ARE READ TOGETHER (2026-12-17, znumjoint; Logic2's Penrose triangle of 12-13:
    # `(dA < dB) & (dB < dC) & (dC < dA)` is false for every value, each comparison alone is Z, and the claim came out
    # OPEN "it could still turn either way"). Ways the open comparisons cannot fall for any value in the box are struck
    # out by a checked certificate; where the core gives ONE forced disposition on every way left, that is the claim's.
    # Nothing else moves: an atom's own verdict stays Z, and a claim the joint reading does not force is as before.
    # ON CREDIT asks too (2026-12-24): `(a >= b & b >= c) -> (a >= c)` reads T now and was left ON CREDIT, "until
    # verification" - while no value of a, b, c makes it false. A T (or F) that every way left confirms is forced.
    # PAST znumjoint's CAP, A SEARCH (2026-12-24, znumjointsearch; the curator: «судья сам всё вычислит»): more than
    # MAX_JOINT open comparisons were not read together at all, and "some allocation of 3 goods between 2 agents is
    # envy-free up to any good" (18 comparisons, true for every valuation) came out OPEN. The search reaches the same
    # conclusion as the walk - one forced disposition on every way not proved impossible - with a checked certificate.
    joint, joint_note, joint_witnesses = None, None, None
    if (core["disposition"] in ("OPEN", "ON CREDIT") or classical_only(core["disposition"])) and not fixed:
        joint = znumjoint.joint(natoms, quantities, marking,
                                lambda way: judge(core_formula, dict(marking, **way))["disposition"])
        if joint is None:
            joint = znumjointsearch.search(natoms, quantities, marking, core_formula)
        if joint and joint["disposition"] is None:
            joint_note, joint_witnesses, joint = joint["note"], joint.get("witnesses"), None   # said, and no verdict from it
        if joint and joint["disposition"] == core["disposition"]:
            joint = None
    # A DIVISOR 0 IN EVERY READING (2026-11-05; ZTL 2.1 §25 on the numeric floor): the atom's value stays Z — no
    # verdict changes — but where the claim's outcome RESTS on it (pinning the atom to T or F would change the
    # disposition), no "measure" order is issued that is known to be unfillable: the claim is E, with the order named.
    # Where the claim stands on other grounds, the bill is empty and nothing changes ("a missing subject halts its own
    # predicate, never the proceeding").
    no_subject = []
    for name in natoms:
        if numeric.get(name, {}).get("no_subject"):
            if any(judge(core_formula, dict(marking, **{name: t}))["disposition"] != core["disposition"]
                   for t in ("T", "F")):
                no_subject.append(name)

    # which comparison atoms are load-bearing for the core disposition?
    bearing = []
    for name in natoms:
        d = dict(marking); d[name] = "Z"
        if judge(core_formula, d)["disposition"] != core["disposition"]:
            bearing.append(name)

    # provenance cap (F2/F3): NO forced verdict rises above ON CREDIT while
    # it rides unearned bounds — in EITHER direction. If truth is not taken
    # on credit, neither is falsity: a refutation bought with borrowed
    # bounds is a refutation on credit. The direction is not lost, it moves
    # to `polarity`; the disposition vocabulary stays the four words.
    # Only LOAD-BEARING credit caps (probe = widening, see znum): a
    # quantity that merely appears in the pedigree buys nothing.
    credit_quantities = sorted({q for n in bearing
                                for q in numeric[n]["pedigree"]})
    # an atom read JOINTLY (`fixed`) rests on every credit quantity of its
    # system: the widening probe re-reads it apart and would see nothing move,
    # so for it the whole credit pedigree bears — the cautious side
    # bounds_bearing's probe, each answer computed ONCE (2026-10-12, the universal stand: a pension portfolio of 14
    # bonds spent 113 s here — every probe re-read the atom's unwidened verdict, and every (atom, quantity) pair was
    # probed twice, here and in the cures below; 41.5 s with the cache, the same verdicts). Same rule as
    # znum.bounds_bearing: widen q to full ignorance, does the atom's verdict move?
    _base, _bear = {}, {}

    def _bears(n, q):
        if fixed and natoms[n][3] in fixed:
            return True
        if (n, q) not in _bear:
            kind, e1, e2 = natoms[n][:3]
            if n not in _base:
                _base[n] = compare(kind, e1, e2, quantities)[0]
            wide = dict(quantities)
            wide[q] = _degrade(quantities[q])
            _bear[(n, q)] = compare(kind, e1, e2, wide)[0] != _base[n]
        return _bear[(n, q)]
    def _measurable(n):
        """The quantities whose measurement can resolve Z atom n (2026-11-02, the materials judge: with Ea
        unknown, "measure kB" and "measure T_rt" were offered — no value of either decides the atom). Probe =
        an IDEAL measurement of q alone: q pinned to a point (its lower end, upper end, middle), the rest as
        declared; q is a cure if some pin gives T or F. An unbounded q cannot be pinned at its ends and is kept.
        If no single quantity cures (the atom needs several narrowed together), every non-point quantity is
        offered, as before — never an empty list for an open atom."""
        kind, e1, e2 = natoms[n][:3]
        wide = [q for q in numeric[n]["used"] if quantities[q]["lo"] != quantities[q]["hi"]]
        cures = []
        for q in wide:
            lo, hi = quantities[q]["lo"], quantities[q]["hi"]
            if lo == -INF or hi == INF:
                cures.append(q)
                continue
            for pt in (lo, hi, (lo + hi) / 2):
                pinned = dict(quantities)
                pinned[q] = dict(quantities[q], lo=pt, hi=pt)
                v = compare(kind, e1, e2, pinned)[0]       # a pin off the type's lattice reads E: not a cure
                if v in ("T", "F"):
                    cures.append(q)
                    break
        return cures or wide
    bearing_credit = sorted({q for n in bearing
                             for q in numeric[n]["pedigree"]
                             if _bears(n, q)})
    disposition, polarity = core["disposition"], None
    if joint:
        # the verdict is the joint reading's; it rides the bounds its certificates used, and nothing else of the box
        disposition = joint["disposition"]
        bearing_credit = sorted(set(bearing_credit) | {q for q in joint["bounds_used"]
                                                       if quantities[q].get("prov") != "earned"})
        credit_quantities = sorted(set(credit_quantities) | set(bearing_credit))
    # the cap covers the CLASSICALLY TRUE verdicts too (2026-10-31): the judge gained
    # them on 2026-10-29 and this line still read only the plain two, so
    # `x <= 10 & (ok -> ok)` with x on credit came out EARNED IF STABLE (now UNEARNED, CLASSICALLY TRUE) while
    # its truth rode x's unearned bounds — a forced verdict above ON CREDIT
    if side(disposition) is not None and bearing_credit:
        polarity = "toward T" if side(disposition) == "T" else "toward F"
        disposition = "ON CREDIT"

    next_check = []
    # §21 discipline: once the verdict is hereditary, remaining checks buy
    # nothing — measure/verify cures are offered only while the claim is
    # still open or riding credit; document cures always accompany credit
    # CLASSICALLY TRUE is settled by verification too (verifying a repeated atom
    # removes the condition), so it earns the same measure/verify cures
    # ... but NOT when the core verdict is forced and only the provenance cap
    # holds it at ON CREDIT (2026-11-02, the materials judge: `(p == 0) |
    # (nc == 0)` with nc = 0 on credit was told "measure p" — a forced verdict
    # is hereditary, resolving p cannot move it; only documenting nc lifts the
    # cap). The test is the CORE disposition, before the cap.
    if (core["disposition"] == "OPEN" or classical_only(core["disposition"])) and not joint:
        for n in natoms:
            if numeric[n]["verdict"] == "Z" and n in core["unverified"]:
                for q in _measurable(n):
                    # a convention has no value to find: the order that can fill it is a declaration
                    next_check.append(f"{'stipulate' if quantities[q].get('convention') else 'measure'} {q}")
                # the witness falls due the moment the measurement lands:
                # a Z atom can show nothing non-bearing yet (re-marking it Z
                # is a no-op, so it never enters `bearing`), and surprising
                # the reader with 'document' AFTER the measure is worse than
                # naming the second-order cure now
                for q in numeric[n]["pedigree"]:
                    next_check.append(f"document {q}")
        for a in core["unverified"]:
            if a not in natoms:
                next_check.append(f"verify {a}")
    # a cure must be able to cure: a credit quantity earns a 'document'
    # line only where the verdict RIDES on its bounds (probe = widening it
    # to full ignorance, type kept), and where the LATTICE is what forces
    # the verdict the open appeal is a different one — contest the type,
    # since a type is a formalization commitment and no witness touches it
    for n in bearing:
        kind, e1, e2, _ = natoms[n]
        # (an atom that is already Z never enters `bearing` — re-marking it
        # Z is a no-op — so every atom here is forced and the probe applies)
        for q in numeric[n]["pedigree"]:
            if _bears(n, q):
                next_check.append(f"document {q}")
        if numeric[n]["verdict"] in ("T", "F"):
            for q in numeric[n]["used"]:
                if type_bearing(kind, e1, e2, quantities, q):
                    next_check.append(
                        f"contest type {q}:"
                        f"{typename(quantities[q]['discrete'])}")

    if joint:
        # a joint verdict rides the bounds its certificates used: where those are unearned, the cure is a document
        for q in joint["bounds_used"]:
            if quantities[q].get("prov") != "earned":
                next_check.append(f"document {q}")

    # the second register, carried through to the sheet: the core reports
    # it over the extracted atoms (nc1, nc2 ...), so translate those back
    # into the comparisons a reader of the sheet actually wrote
    def _say(a):
        return natoms[a][3] if a in natoms else a
    # A FLOOR LIMIT (zfunc.FloorLimit, 2026-11-24): the atom is a mark because the floor cannot read a value that
    # exists; the order says that, first — measuring cannot cure it, a wider floor can
    limits = [f"the floor cannot read {numeric[n]['comparison']}: {numeric[n]['floor_limit']}"
              for n in natoms if numeric.get(n, {}).get("floor_limit")]
    if limits:
        next_check = limits + next_check
    if no_subject:
        disposition, polarity = "E", None
        next_check = ([f"repair the claim: {numeric[n]['comparison']}: {numeric[n]['no_subject']}" for n in no_subject]
                      + [c for c in next_check if not any(c.split(" ", 1)[-1] in numeric[n]["used"] for n in no_subject)])
    if joint:
        # the two-valued answer travels with the disposition: on every way left the claim has ONE value
        _t = "T" if side(joint["disposition"]) == "T" else "F"
        core = dict(core, verdict=_t, forced=_t, pending=[], joint_numeric=True)
    return {"formula": formula, "core_formula": core_formula.strip(),
            "numeric_atoms": numeric, "core": core,
            "forced": core["forced"],
            "pending": [_say(a) for a in core["pending"]],
            **({"joint": joint} if joint else {}),
            **({"joint_note": joint_note} if joint_note else {}),
            **({"joint_witnesses": joint_witnesses} if joint_witnesses else {}),
            "disposition": disposition, "polarity": polarity,
            "credit_quantities": credit_quantities,
            "bearing_credit": bearing_credit,
            "next_check": sorted(set(next_check), key=next_check.index)}


def _attribute(why, used, quantities):
    """Who is answerable for this E: a named quantity, or a pairing."""
    m = re.match(r"^(\w+):", why or "")
    if m and m.group(1) in quantities:
        n = m.group(1)
        return {"culprits": [n], "culprit_kind": "declaration",
                "signatures": [quantities[n]["witness"] or "(unsigned)"]}
    return {"culprits": sorted(used), "culprit_kind": "pairing",
            "signatures": []}


def e_census(claims):
    """Who produces the unjudgeable, and how often.

    One E is an honest mistake — a type nobody thought through, two units
    that should never have met. A STREAM of E from one signature is
    something else, and it is the only handle we have on intent: a single
    claim never shows whether the broken declaration was careless or
    deliberate, and a distribution does. Built 2026-08-12 after the
    curator's question about living with an attack that cannot be
    prevented: do not try to bar E — COUNT it, and give it an address."""
    by_signature, by_quantity, judged, stopped, pairings = {}, {}, 0, [], []
    for label, formula, data in claims:
        quantities, marks = parse_quantities(data)
        r = judge_sheet_claim(formula, quantities, marks)
        judged += 1
        if r["disposition"] != "E":
            continue
        stopped.append((label, r["why"]))
        for n in r.get("culprits", []):
            by_quantity[n] = by_quantity.get(n, 0) + 1
        for sig in r.get("signatures", []):
            by_signature[sig] = by_signature.get(sig, 0) + 1
        if r.get("culprit_kind") == "pairing":
            pairings.append(tuple(r["culprits"]))
    return {"claims": judged, "unjudgeable": len(stopped),
            "stopped": stopped, "pairings": pairings,
            "by_signature": by_signature, "by_quantity": by_quantity}


def load_sheet(path):
    """label :: formula :: quantities-and-marks  (one claim per line;
    '#' comments; separator '::' as in ztljudge)."""
    claims = []
    for raw in open(path, encoding="utf-8"):
        line = raw.split("#", 1)[0].strip()
        if not line:
            continue
        parts = [p.strip() for p in line.split("::")]
        if len(parts) != 3:
            raise ValueError(f"claim needs 'label :: formula :: data': {raw!r}")
        claims.append((parts[0], parts[1], parts[2]))
    return claims


def judge_sheet(claims):
    rows = []
    for label, formula, data in claims:
        quantities, marks = parse_quantities(data)
        r = judge_sheet_claim(formula, quantities, marks)
        r["label"] = label
        rows.append(r)
    return rows


# ================================================================ the ride
SHEET = [
    # our own live claims, as they stood on 2026-08-10
    ("phase_a_rate",
     "detected == attempted",
     "detected=50 earned:eh3-scored-40712058, attempted=50 earned:sealed-manifest-32b85214"),
    ("phase_a_rate_padded",                    # the dishonest cousin: 8-class
     "detected == attempted",                  # denominator never measured
     "detected=50 earned:eh3-scored-40712058, attempted=70 credit"),
    ("smeta",
     "sum(line1,line2,line3) <= budget & invoices_booked",
     "line1=1000 earned:inv-17, line2=2000 earned:inv-18, "
     "line3=[500,3000] credit, budget=5000 earned:order-o4, invoices_booked=T"),
    ("eligibility_employees",
     "employees < 75",
     "employees=? credit"),
    ("snapshot_pin",                           # the snapshot-citation catch
     "theorems == 371",
     "theorems=371 earned:tag-downstream-v0.2-56e1ff0"),
    ("snapshot_vs_current",                    # same words, current corpus
     "theorems == 371",
     "theorems=405 earned:axiom-audit-2026-08-10"),
    ("kopecks",                                # exactness: an honest sum
     "line1 + line2 == total",                 # floats refuted this one
     "line1=29.7 decimal1 earned:inv-1, line2=0.3 decimal1 earned:inv-2, "
     "total=30 earned:order-44"),
    ("shared_whole",                           # 8 slices, 3 eaters, no knife
     "share == slices / eaters",
     "share=? int, slices=8 earned:cheque-771, eaters=3 earned:cheque-771"),
    ("remont_estimate",                        # derived units, the first
     "s * rate <= budget & contract_signed",   # thing a real estimate needs
     "s=60 earned:plan m2, rate=500 earned:price RUB/m2, "
     "budget=[30000,35000] credit RUB, contract_signed=T"),
    ("negated_rate",                           # a comparison under '~'
     "~(detected == attempted)",               # (parenthesised: unparseable
     "detected=50 earned:eh3-scored-40712058, attempted=70 credit"),  # till
    ("parens_xor",                             #  2026-08-11)
     "(x > 10) ^ ok",
     "x=[20,30] earned:meter-3, ok=F"),
    ("nested_parens",
     "((line1 + 1) <= budget) & booked",
     "line1=1000 earned:inv-17, budget=5000 earned:order-o4, booked=T"),
    ("shared_thirds",                          # the same words, knife allowed
     "share == slices / eaters",
     "share=? frac3, slices=8 earned:cheque-771, eaters=3 earned:cheque-771"),
]


if __name__ == "__main__":
    print("=" * 72)
    print("ZNUMJUDGE — the claims sheet, ridden on our own live claims")
    print("=" * 72)
    rows = judge_sheet(SHEET)
    for r in rows:
        print(f"\n  [{r['label']}]  {r['formula']}")
        for n, info in r["numeric_atoms"].items():
            ped = f"  credit:{info['pedigree']}" if info["pedigree"] else ""
            print(f"      {n}: {info['comparison']}  ->  {info['verdict']}{ped}")
        print(f"      -> {r['disposition']}"
              + (f" ({r['polarity']})" if r["polarity"] else "")
              + (f"   next: {r['next_check']}" if r["next_check"] else ""))

    by = {r["label"]: r for r in rows}
    # the honest 6/6-measured rate is EARNED outright
    assert by["phase_a_rate"]["disposition"] == "EARNED"
    # the padded 8-class rate is REFUTED: 50 == 70 is forced false — and
    # the falsity itself rides the CREDIT denominator, so the refutation
    # is on credit too; either way, never EARNED
    # falsity is not taken on credit either: the padded rate is refuted by
    # a denominator nobody witnessed, so it is capped, with its direction kept
    assert by["phase_a_rate_padded"]["disposition"] == "ON CREDIT"
    assert by["phase_a_rate_padded"]["polarity"] == "toward F"
    assert by["phase_a_rate_padded"]["credit_quantities"] == ["attempted"]
    # smeta: numeric side open (wide line3) AND a propositional atom rides
    assert by["smeta"]["disposition"] == "OPEN"
    assert by["smeta"]["next_check"] == ["measure line3", "document line3"]
    # eligibility: the UNRESOLVED_OWNER_FACT, mechanically
    assert by["eligibility_employees"]["disposition"] == "OPEN"
    assert by["eligibility_employees"]["next_check"] == ["measure employees",
                                                         "document employees"]
    # snapshot discipline: pinned figure EARNED; same words against the
    # current corpus REFUTED — the citation catch as a verdict
    assert by["snapshot_pin"]["disposition"] == "EARNED"
    assert by["snapshot_vs_current"]["disposition"] == "REFUTED"
    # exact rationals: 29.7 + 0.3 == 30 is EARNED (on floats it was REFUTED —
    # a false accusation against an honest invoice, MEASURED 2026-08-11)
    assert by["kopecks"]["disposition"] == "EARNED"
    # the lattice refutes, and says the appeal that is actually open: no
    # document about `share` can help, only contesting the encoding
    assert by["shared_whole"]["disposition"] == "REFUTED"
    assert by["shared_whole"]["next_check"] == ["contest type share:int"]
    # allow thirds and the same words stop being a refutation
    assert by["shared_thirds"]["disposition"] == "OPEN"
    assert by["shared_thirds"]["next_check"] == ["measure share",
                                                 "document share"]
    # a comparison wrapped in parentheses is still a comparison: the
    # formula's parens stay with the formula, the atom is read out of them
    assert by["negated_rate"]["disposition"] == "ON CREDIT"
    assert by["negated_rate"]["polarity"] == "toward T"   # ~F, on credit
    assert by["negated_rate"]["next_check"] == ["document attempted"]
    # derived units compose by EXPONENTS: m2 · RUB/m2 = RUB, so the estimate
    # is judged, not rejected as a formalization error
    assert by["remont_estimate"]["disposition"] == "ON CREDIT"
    assert by["remont_estimate"]["polarity"] == "toward T"
    assert by["remont_estimate"]["next_check"] == ["document budget"]
    assert by["parens_xor"]["disposition"] == "EARNED"
    assert by["nested_parens"]["disposition"] == "EARNED"
    # ---- what is still undecided on the sheet
    print()
    print("-" * 72)
    print("THE PENDING LIST ON A SHEET — which part is still undecided")
    for data, formula in (("a=[0,10] credit, b=5 earned:doc, ok=Z", "a <= b & ok"),
                          ("a=1 earned:doc, b=5 earned:doc, ok=Z", "a <= b | ok")):
        q, m = parse_quantities(data)
        r = judge_sheet_claim(formula, q, m)
        print(f"   {formula:14} {r['disposition']:8} forced={r['forced']} "
              f"pending={r['pending']}")
    q, m = parse_quantities("a=[0,10] credit, b=5 earned:doc, ok=Z")
    assert judge_sheet_claim("a <= b & ok", q, m)["pending"] == ["a <= b", "ok"]
    q, m = parse_quantities("a=1 earned:doc, b=5 earned:doc, ok=Z")
    assert judge_sheet_claim("a <= b | ok", q, m)["pending"] == []
    print("   and the pending list speaks the sheet's own language: the")
    print("   comparison as written, not the internal atom name. In the")
    print("   second line the hole in `ok` is real and irrelevant — the")
    print("   comparison already decided the matter.")

    # ---- the E census: counting what cannot be judged, by signature
    print()
    print("-" * 72)
    print("THE E CENSUS — who produces the unjudgeable, and how often")
    audit = [
        ("clause_7a", "headcount <= cap",
         "headcount=[0.2,0.9] earned:reg-7 int, cap=75 earned:law"),
        ("clause_7b", "fee == area",
         "fee=5 earned:reg-7 RUB, area=3 earned:plan m2"),
        ("invoice_11", "line <= total",
         "line=1000 earned:inv-2, total=5000 earned:inv-2"),
        ("clause_7c", "quota >= 1",
         "quota=[0.1,0.4] earned:reg-7 int, floor=1 earned:law"),
    ]
    census = e_census(audit)
    print(f"   claims judged: {census['claims']}, "
          f"unjudgeable: {census['unjudgeable']}")
    for label, why in census["stopped"]:
        print(f"     {label:11} E — {why}")
    print(f"   charged to a signature: {census['by_signature']}")
    print(f"   charged to no one, a pairing: {census['pairings']}")
    assert census["unjudgeable"] == 3
    assert census["by_signature"] == {"reg-7": 2}
    assert census["pairings"] == [("area", "fee")]
    print("   two of the three are charged to reg-7; the third is charged")
    print("   to nobody, because a unit mismatch has no single author.")
    print("   Intent is invisible in a single claim and perfectly visible")
    print("   in the distribution — which is the only handle this corpus")
    print("   has on it, and it is enough to name a source.")
    print()
    print("-" * 72)
    print("CLASSICALLY TRUE ON A SHEET (2026-10-31) — the cap and the cures reach it")
    for f, sheet, want_disp, want_pol, want_cure in [
            ("ok -> ok", "x=[1,5] credit, ok=Z", "UNEARNED, CLASSICALLY TRUE", None, "verify ok"),
            ("x <= 10 & (ok -> ok)", "x=[1,5] credit, ok=Z", "ON CREDIT", "toward T", "document x"),
            ("x <= 10 & (ok -> ok)", "x=[1,5] earned:m1, ok=Z", "UNEARNED, CLASSICALLY TRUE", None, "verify ok"),
            ("x >= 10 | (ok & ~ok)", "x=[1,5] credit, ok=Z", "ON CREDIT", "toward F", "document x")]:
        q, m = parse_quantities(sheet)
        r = judge_sheet_claim(f, q, m)
        print(f"   {f:24} | {sheet:24} -> {r['disposition']:17} {r['polarity'] or ''}  {r['next_check']}")
        assert r["disposition"] == want_disp and r["polarity"] == want_pol, (f, sheet, r["disposition"])
        assert want_cure in r["next_check"], (f, sheet, r["next_check"])
    # a cure must be able to cure (2026-11-02, the materials judge): a forced verdict held at ON CREDIT is lifted by
    # documenting, never by measuring an atom it does not rest on; and an open atom is cured only by a quantity
    # whose exact value can decide it — not by sharpening an already sharp constant beside an unknown one
    for f, sheet, want in [
            ("(p == 0) | (nc == 0)", "p=[0,1] int credit, nc=0 int credit", ["document nc"]),
            ("x * exp(e / k) >= 1", "x=[1,2] earned:m, e=? credit, k=[99/100,101/100] earned:c", ["measure e", "document e"]),
            ("a + b >= 10", "a=[0,20] credit, b=[0,1] credit", ["measure a", "document a", "document b"]),
            ("a + b >= 10", "a=[0,6] credit, b=[0,6] credit", ["measure a", "measure b", "document a", "document b"])]:
        q, m = parse_quantities(sheet)
        r = judge_sheet_claim(f, q, m)
        print(f"   {f:24} | {sheet:40} -> {r['disposition']:10} {r['next_check']}")
        assert r["next_check"] == want, (f, sheet, r["next_check"])
    print("   a verdict that rides credit stays ON CREDIT whatever its stability;")
    print("   a stable-only verdict names the atom whose verification removes the")
    print("   condition.")
    # (2026-11-05) A DIVISOR 0 IN EVERY READING: E with the order named where the claim rests on it, the value Z as
    # before (a disjunction standing on another ground stays EARNED); a divisor that only MAY be 0 stays OPEN "measure"
    import znum as _zn
    _dz = [("x / y >= 1", "x=[2,2] earned:a, y=[0,0] earned:b", "E", "nothing to check"),
           ("x / y >= 1", "x=[0,0] earned:a, y=[0,0] earned:b", "E", "stipulated"),
           ("x / y >= 1", "x=[2,2] earned:a, y=[-1,1] earned:b", "OPEN", "measure y"),
           ("x / y >= 1", "x=[2,2] earned:a, y=[1,2] earned:b", "EARNED", None),
           ("(x / y >= 1) | (x >= 1)", "x=[2,2] earned:a, y=[0,0] earned:b", "EARNED", None),
           ("(x / y >= 1) & (x >= 1)", "x=[2,2] earned:a, y=[0,0] earned:b", "E", "nothing to check")]
    for f, sheet, want, order in _dz:
        qs, mk = parse_quantities(sheet)
        r = judge_sheet_claim(f, qs, mk)
        assert r["disposition"] == want and (order is None or any(order in c for c in r["next_check"])), (f, sheet, r)
    _zn.ZERO_DIV_AS_Z[0] = True       # the pre-2026-11-05 reading, as a sabotage: 2/0 >= 1 was OPEN "measure ..."
    try:
        qs, mk = parse_quantities(_dz[0][1])
        assert judge_sheet_claim(_dz[0][0], qs, mk)["disposition"] == "OPEN"
    finally:
        _zn.ZERO_DIV_AS_Z[0] = False
    print("   a divisor 0 in every reading: E with the order named ('nothing to check, ever' for x/0, 'a value")
    print("   must be stipulated' for 0/0) where the claim rests on it; a divisor that may be 0: OPEN, measure it.")
    # (2026-11-05) A CONVENTION: the cure for its width is "stipulate", never "measure" — and NOTHING else moves.
    # Both sides: (1) every claim gets the same disposition and polarity with and without the token, on a battery of
    # sheets — the token cannot buy or cost a verdict; (2) the only difference in the cures is measure <-> stipulate
    # for the convention quantity itself; an empirical quantity beside it keeps "measure"; (3) convention + sample is
    # refused by form. Sabotage: issuing "stipulate" for every quantity must break (2).
    _conv_cases = [("P == 1/2", "P=[1/4,1/2] earned:three"), ("P >= 1/4", "P=[1/4,1/2] earned:three"),
                   ("P > 1/2", "P=[1/4,1/2] credit"), ("P == 1/2", "P=[1/4,1/2] credit"),
                   ("P * n >= 10", "P=[1/4,1/2] earned:three, n=[10,40] earned:c"),
                   ("(P >= 1/3) & ok", "P=[1/4,1/2] earned:three, ok=Z"),
                   ("(P >= 1/3) | (n > 5)", "P=[1/4,1/2] earned:three, n=[0,9] credit"),
                   ("P * n >= 10", "P=[1/4,1/2] earned:three, n=[0,100] credit")]

    def _conv(sheet):
        return sheet.replace("P=[1/4,1/2] earned:three", "P=[1/4,1/2] earned:three convention") \
                    .replace("P=[1/4,1/2] credit", "P=[1/4,1/2] credit convention")
    for f, sheet in _conv_cases:
        a = judge_sheet_claim(f, *parse_quantities(sheet))
        b = judge_sheet_claim(f, *parse_quantities(_conv(sheet)))
        assert (a["disposition"], a["polarity"]) == (b["disposition"], b["polarity"]), (f, sheet, a, b)
        assert [c.replace("measure P", "stipulate P") for c in a["next_check"]] == b["next_check"], (f, a, b)
        assert not any(c.startswith("measure P") for c in b["next_check"])
        assert not any(c.startswith("stipulate") and c != "stipulate P" for c in b["next_check"])
    # P pinned to 1/2 decides it (n >= 30), n pinned to 50 decides it (P >= 1/4): both are cures, of two kinds
    _b = judge_sheet_claim("P * n >= 10", *parse_quantities(_conv("P=[1/4,1/2] earned:three, n=[30,50] credit")))
    assert "stipulate P" in _b["next_check"] and "measure n" in _b["next_check"], _b
    try:
        parse_quantities("P=[0,1] convention sample")
        raise AssertionError("convention + sample was accepted")
    except ValueError:
        pass
    print("   a convention: the same verdict with and without the token on every case; its cure reads 'stipulate',")
    print("   an empirical quantity beside it keeps 'measure'; 'convention' with 'sample' is refused by form.")
    print()
    print("=" * 72)
    print("ZNUMJUDGE GREEN — mixed formulas judged by the unchanged core;")
    print("numeric atoms carry their two axes; the provenance cap holds")
    print("(no claim rises above ON CREDIT on unearned bounds); next_check")
    print("names the cure per quantity: measure / document / contest type /")
    print("verify — and only cures that can cure (carriers probed by widening).")
