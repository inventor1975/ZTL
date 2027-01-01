# -*- coding: utf-8 -*-
"""
ztljudge — a closed, abstract tool over the unchanged ZTL core.

Not the studio (no web, no NL, no service): a self-contained instrument
that lives in the repository, that a fork downloads and runs for itself.
It does not touch the core — it only reads a formula, formalizes it, passes
it through the kernel (`ztl.ev`, `zverify.grade`), and reports what
happened. Deliberately abstract: no a downstream consumer, no certificates, no
institutional apparatus — those are specialised elsewhere, on top of this.

Three operations, and they are STEPWISE, not a batch pipeline. You hand it
one formula and it is checked; you hand it a second and it is checked; you
hand it both and an operator, and they are glued:

    check(text, marking)                 → what happened to this claim
    check(other, marking)                → what happened to that one
    join(text, other, operator, marking) → glue the two by the operator

"Formalize" here means parse a formula written in plain symbols
(~ ∧→&, | ∨, -> →, ^ ⊕, = ↔, parentheses) into the kernel's own form; the
kernel is unchanged and does the judging. A marking says which atoms are
verified (T/F) and which are not (Z, the default) — truth is never granted
on credit, so a dirty atom stays a mark.

Run:  python3 ztljudge.py                 (a worked stepwise session)
      python3 ztljudge.py -i              (interactive: check / join / mark)
"""
import itertools
import os
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, _HERE)

from zread import N, _comb, _G, outcome, ph_not, stable as zread_stable
from ztl import T, F, Z, VALUES, NOT, AND, OR, IMP, XOR, XNOR, ev  # noqa: E402
from zverify import grade                                          # noqa: E402

# The mark of a MISSING SUBJECT. Spelled out here rather than imported: `znum`
# imports this module, so the dependency may not run the other way. It is the
# same symbol and the same meaning as `znum.E` — and the same disposition the
# numeric floor has carried since 2026-08-12, where no admissible reading of a
# comparison exists. That floor could reach it (an empty domain names itself);
# this one could not, because a plain atom has no domain to be empty. Now it
# can, by DECLARATION: a marking may say `{"weapon_carries_trace": E}`.
E = "E"

# ---- the operators a join may glue by (the kernel's own connectives) -------
BINOPS = {"∧": AND, "&": AND, "∨": OR, "|": OR, "→": IMP, "->": IMP,
          "⊕": XOR, "^": XOR, "↔": XNOR, "=": XNOR}
_OP_NAME = {"∧": "∧", "&": "∧", "∨": "∨", "|": "∨", "→": "→", "->": "→",
            "⊕": "⊕", "^": "⊕", "↔": "↔", "=": "↔"}


# --------------------------------------------------------------- formalize
def _tokens(s):
    out, i = [], 0
    two = {"->"}
    # `<->` — ТРЕТЬЕ НАПИСАНИЕ уже существующего оператора, не новый оператор.
    # Добавлено 2026-09-21 по слову куратора. Почему понадобилось: справка
    # студии и `zfl.validate` считали `<->` законным, а сюда он не доходил —
    # `<` не входит ни в двухсимвольные токены, ни в односимвольные, и разбор
    # падал с «stray character '<'». Документ проходил проверку ФОРМЫ и умирал
    # на ВЕРДИКТЕ: для пользователя худший вид отказа — форма зелёная, ответа
    # нет. Семантика не меняется ни на клетку: `=` и `↔` уже дают xnor, это
    # просто третий способ написать то же самое. Проверять ДЛИННЫЙ токен надо
    # ПЕРВЫМ, иначе `<-` откусится раньше и снова получится мусор.
    three = {"<->"}
    while i < len(s):
        c = s[i]
        if c.isspace():
            i += 1
        elif s[i:i + 3] in three:
            out.append("↔"); i += 3
        elif s[i:i + 2] in two:
            out.append(s[i:i + 2]); i += 2
        elif c in "()~&|^=∧∨¬→⊕↔":
            out.append("¬" if c == "~" else c); i += 1
        elif c.isalnum() or c == "_":
            j = i
            while j < len(s) and (s[j].isalnum() or s[j] == "_"):
                j += 1
            out.append(s[i:j]); i = j
        else:
            raise ValueError(f"stray character {c!r}")
    return out


_BIN = {"&": "and", "∧": "and", "|": "or", "∨": "or", "->": "imp",
        "→": "imp", "^": "xor", "⊕": "xor", "=": "xnor", "↔": "xnor"}
_PREC = {"xnor": 1, "imp": 2, "xor": 3, "or": 4, "and": 5}


def formalize(text):
    """Parse a plainly-written formula into the kernel's AST. This is the
    'formalize' step; the kernel does the rest, unchanged."""
    toks = _tokens(text)
    pos = [0]

    def peek():
        return toks[pos[0]] if pos[0] < len(toks) else None

    def eat():
        t = toks[pos[0]]; pos[0] += 1; return t

    def atom():
        t = peek()
        if t == "(":
            eat(); e = expr(0)
            if peek() != ")":
                raise ValueError("missing )")
            eat(); return e
        if t in ("¬", "~"):
            eat(); return ("not", atom())
        if t is None or t in _BIN or t == ")":
            raise ValueError("expected a formula")
        return eat()

    def expr(minp):
        left = atom()
        while True:
            t = peek()
            if t in _BIN and _PREC[_BIN[t]] >= minp:
                op = _BIN[eat()]
                right = expr(_PREC[op] + 1)
                left = (op, left, right)
            else:
                return left

    e = expr(0)
    if pos[0] != len(toks):
        raise ValueError("trailing input")
    return e


def _atoms(phi, acc=None):
    acc = set() if acc is None else acc
    if isinstance(phi, str):
        if phi not in VALUES:
            acc.add(phi)
    else:
        for s in phi[1:]:
            _atoms(s, acc)
    return acc


def _show(phi):
    if isinstance(phi, str):
        return phi
    if phi[0] == "not":
        return "¬" + _show(phi[1])
    sign = {"and": "∧", "or": "∨", "imp": "→", "xor": "⊕", "xnor": "↔"}[phi[0]]
    return f"({_show(phi[1])} {sign} {_show(phi[2])})"


MARKS = VALUES + (E,)


def _read_mark(atom, v):
    """One mark, read or refused. Case does not matter (the file loader has
    always read `t` as T); anything that is not T, F, Z or E is refused, not
    read. MEASURED 2026-09-24: `{"q": "maybe"}` and `{"q": "t"}` reached the
    connectives as they were and made `p & q` REFUTED; `M`, zverify's mark,
    happened to act as Z."""
    v2 = v.strip().upper() if isinstance(v, str) else v
    if v2 not in MARKS:
        hint = (" — 'M' is zverify's mark; here the dirty mark is Z"
                if v2 == "M" else "")
        raise ValueError(f"unknown mark {v!r} for {atom!r}: a mark is T, F, "
                         f"Z or E{hint}")
    return v2


def _full(phi, marking):
    """Every atom gets a value; anything unspecified is Z (default deny of
    trust — never on credit). A mark given is checked (`_read_mark`)."""
    m = {a: Z for a in _atoms(phi)}
    m.update({k: _read_mark(k, v) for k, v in (marking or {}).items()})
    return m


def _kernel(m):
    """What the KERNEL is allowed to see. An absent subject reaches the
    connectives as an ordinary mark, and this is a measured decision, not a
    convenience: distinguishing 'no subject' from 'dirty' changes no
    verdict anywhere (`lab/desc/`), because E is not a value of the logic — it
    is a fact about the claim's subject. So the kernel is left exactly as it
    was, and the distinction is spent where it was measured to bite: on the
    DISPOSITION and on the order to verify."""
    return {a: (Z if v == E else v) for a, v in m.items()}


# ------------------------------------------------------------------- report
def _grade_marking(m):
    """zverify speaks the E12 mark dialect, where the mark symbol is 'M';
    ztljudge marks the dirty atom with the value Z. Translate Z→'M' so
    the warranty grade actually SEES the marks — otherwise it finds none, the
    refinement set is a singleton, and every verdict reads 'hereditary'."""
    return {a: ("M" if v in (Z, E) else v) for a, v in m.items()}


def _forced(phi, m):
    """The FORCED outcome (pure branch, curator 2026-11-22: only ZTL), and a label saying who is responsible.

    Returns (value, atoms), value T / F / N. The greedy register decides — it burns the mark and answers now.
    This one asks ZTL's own question of the whole claim: is it T (F) under EVERY reading of every occurrence of
    the dirty atoms (`zread.reach`, Lean `ZRead.rd`)? If neither, it is N — "not forced", the solver's phase,
    never the mark Z. No Kleene table: the value of a compound is the outcome of the product of its parts'
    readings, and the per-connective rules are DERIVED (Lean `ZForced.fo_conj` …, `foC_eq_fo`). A dirty atom is
    not forced either way, stays not forced under negation, and is ABSORBED by a decisive partner (n & F is F,
    n | T is T). That absorption is the useful part: it means a hole only keeps the answer pending while it is
    LOAD-BEARING, so the responsible atoms fall out of one evaluation
    instead of n probes.

    The label tracks DIRTY atoms only, and it is a SOUND
    OVER-APPROXIMATION of the load-bearing ones. The sound half is now
    PROVED, not merely measured: `lean/Receipt.lean`, `receipt_complete`,
    empty axiom list — for the whole language and every valuation, a
    dirty atom the label omits cannot change the answer. Read the
    other way, an atom that could change it is always on the receipt, so
    a refusal never withholds a verdict for a reason it failed to name.
    (The Lean `labF` is this function, asked of both engines rather than
    argued: `bridge.py`, 609 questions, zero divergences.)

    AND IT COVERS THE VERDICT, not only this column. `pending` is printed
    beside a GREEDY verdict, and `receipt_complete_greedy` proves the
    same guarantee there — a dirty atom off the label cannot move
    `ev` either. That was measured before it was proved and I had
    predicted the opposite: the greedy register is non-monotone, so a
    branch the forced outcome calls decisive looked like where the receipt would
    leak. It does not, because whenever the forced outcome commits the
    greedy one agrees with it (`greedy_agrees_when_decided`), and the
    greedy tables absorb exactly where the label drops a branch.

    THE OVER-APPROXIMATION IS MUCH SMALLER THAN WE SAID (measured
    2026-08-20, `lab/label/`). The earlier figures — 16% of pending cells
    at depth 2, 35% at depth 6 — counted an atom as innocent when no
    change to it ALONE moved the answer. That probe is too weak: this
    corpus's own width measurement shows cells where no single ground
    moves the matter and a pair does. Against the right notion — the
    union of minimal JOINTLY moving sets — the label is EXACT in 93% of
    cells, and never once too small (14,530 cells, zero violations).

    The remaining 7% is a genuine over-approximation and it has one
    cause. `p ∧ (p ∨ q)` with both dirty names `q`, which cannot
    move anything: the analysis reads the two branches independently,
    sees the right one could reach F, and does not notice that it gets
    there only when `p` is F — at which point the left branch has already
    decided the matter. Occurrence-independence again, the same root as
    `¬¬Z = T` and as the lost tautologies.

    AND THE 7% IS ENTIRELY A MULTIPLICITY EFFECT — measured 2026-08-20
    (`lab/label/`: 128,372 linear cells, zero inexact) and then PROVED
    (`lean/LabelExact.lean:label_exact_linear`, zero axioms). On a LINEAR
    claim — every dirty ground mentioned at most once — every atom
    the receipt names is one the answer is genuinely waiting on: there is
    a definite reading of the other dirty grounds under which
    answering this one yes and answering it no give different verdicts.
    All 13-18% of the inexactness sits in cells where some marked atom
    occurs twice, and `clash_names_an_idle_atom` shows the hypothesis is
    load-bearing: `p ∧ ¬p` names `p`, which no reading can move.

    Put beside `Linear.linear_no_loss`, that gives the whole picture for
    linear claims, both halves now machine-checked: **the judge loses no
    truth and names no irrelevant ground.** The only imperfection left
    there is the over-grant, and that one comes from the collapse
    `¬Z = F`, not from multiplicity.

    NOT CLOSABLE BY DEMAND PROPAGATION — tried and measured. A
    demand-driven label over reachable sibling values was built as a
    prototype and matched this one cell for cell: same 93%, not one cell
    narrower. The existing label already IS that analysis. Closing the 7%
    needs relational tracking of shared occurrences across branches,
    which is not cheap.
    The first draft of this docstring claimed "carriers for free in one
    pass", which the measurement refused. (Label propagation of this
    kind is old — de Kleer's ATMS, 1986 — and is named here rather than
    presented as new. A first draft also reported a `justified_by` field
    for decided values; it was always empty, because a label of holes
    cannot say who decided. The field was removed rather than renamed.)"""
    if isinstance(phi, str):
        if phi in (T, F, Z):
            # A CONSTANT IS NOT AN ATOM (2026-09-27, the cloud red team, PR #3): it is never in the marking, so
            # it used to read as dirty and land on the receipt as a pending ground. Its value is itself
            # (a constant Z is read both ways: not forced), and there is nothing to verify.
            return (N if phi == Z else phi), set()
        v = m.get(phi, Z)
        return (N, {phi}) if v == Z else (v, set())
    op = phi[0]
    if op == "not":
        v, lab = _forced(phi[1], m)
        return (ph_not(v), lab)
    (a, la), (b, lb) = _forced(phi[1], m), _forced(phi[2], m)
    # the value of the compound is the outcome of the PRODUCT of the parts' readings (zread, one pass)
    val = outcome(_comb(_G[op], _pair(a), _pair(b)))
    if op == "imp":
        # FROM THE VALUES IN HAND (2026-09-27, PR #4): ~a keeps a's label.
        a = ph_not(a)
        op = "or"
    if op == "and":
        if a == F:
            return val, la
        if b == F:
            return val, lb
        return val, (set() if val == T else la | lb)
    if op == "or":
        if a == T:
            return val, la
        if b == T:
            return val, lb
        return val, (set() if val == F else la | lb)
    if op in ("xnor", "xor"):
        return val, (la | lb if N in (a, b) else set())
    raise ValueError(op)


def _pair(x):
    """the reached readings of a part whose outcome is x"""
    return (x != F, x != T)


def _happened(phi, m, budget=None):
    """What the kernel did with one claim, as a dict.

    `budget` идёт СЮДА, а не в `zverify.grade` через голову судьи, и это не
    вкусовщина. `grade` говорит на диалекте меток, где метка — это 'M', а
    здесь она 'Z'; перевод делает `_grade_marking`. Зовущий напрямую его
    пропускает, меток не остаётся, множество уточнений вырождается в точку
    и ВСЯКИЙ разряд читается `hereditary`. Промерено 21.09 на живом обзоре:
    разметка из 13 меток дала `hereditary` вместо `until-verification`.
    Поэтому бюджет добавлен во ВХОД, чтобы обходить вход не приходилось."""
    k = _kernel(m)
    v = ev(phi, k)
    if budget is None:
        # PAST THE OLD COUNT, THE GRADE GOES BY FORM (2026-11-30). zfl refused every claim with more than
        # _EXACT_REPEATED repeated plain atoms; it now admits those within zreach's form cap, and on them the grade's
        # old exact walk is exponential in the COUNT — MEASURED today: six independent blocks "xor of 10 <-> xor of
        # 10", 60 atoms, width 10: 31 s, all of it zverify._values. So past the count the grade gets the budget of
        # the old count: over it each bit takes the exact pass `zreach` (lean/ZReach.lean) and refuses aloud only
        # where that pass refuses by form — `check_budget_never_lies`: a budget never changes a grade, it only
        # replaces it with a refusal. At or under the count nothing changes: no budget, the old exact path.
        if _past_count(phi, m):
            budget = 2 ** _EXACT_REPEATED
    g = grade(phi, _grade_marking(m), budget)
    unver = sorted(a for a in _atoms(phi) if m.get(a, Z) == Z)
    gone = sorted(a for a in _atoms(phi) if m.get(a) == E)
    lv, lab = _forced(phi, k)
    return {"formula": _show(phi), "verdict": v, "grade": g,
            "marking": {a: m[a] for a in sorted(_atoms(phi))},
            # Z is a DIRTY parameter (2026-10-25): not ours, free to change between two reads; "dirty" is the name
            # of this list from now on, "unverified" the older one, kept so clients do not break (to be retired in
            # a later release, announced in the CHANGELOG first).
            "dirty": unver,
            "unverified": unver,
            # NOT a sub-list of `unverified`, and the separation is the whole
            # point: a dirty atom is an open question, an absent one is
            # no question at all. Nothing may be ASKED of the atoms named here.
            "absent": gone,
            # the second register, as a COLUMN beside the verdict and never in place of it: greedy says
            # whether to sign, the forced outcome says whether the matter is still running (N = not forced)
            "forced": lv,
            "pending": sorted(lab) if lv == N else []}


def check(text, marking=None, budget=None):
    """Formalize one formula, pass it through the kernel, report what
    happened.

    `budget` — потолок на перебор в ГАРАНТИИ; None оставляет прежнее
    поведение слово в слово. Вердикт линеен и отдаётся всегда, см.
    `zverify.grade`."""
    phi = formalize(text)
    return _happened(phi, _full(phi, marking), budget)


def join(text_a, text_b, operator, marking=None):
    """Check both, then glue them by `operator` and report the join."""
    a, b = formalize(text_a), formalize(text_b)
    if operator not in BINOPS:
        return {"status": "REFUSED",
                "reason": f"{operator!r} is not a connective "
                          f"({'/'.join(sorted(set(_OP_NAME.values())))})"}
    m = _full(("and", a, b), marking)          # one shared marking for both
    ra, rb = _happened(a, m), _happened(b, m)
    vj = BINOPS[operator](ra["verdict"], rb["verdict"])
    jphi = (_BIN[operator], a, b)
    gj = grade(jphi, _grade_marking(m), 2 ** _EXACT_REPEATED if _past_count(jphi, m) else None)
    return {"left": ra, "right": rb, "operator": _OP_NAME[operator],
            "joined_formula": _show((_BIN[operator], a, b)),
            "verdict": vj, "grade": gj,
            "glued": vj == T,
            "reading": _read(_OP_NAME[operator], ra["verdict"],
                             rb["verdict"], vj)}


def _moves(phi, m, a):
    """Would filling this one ground move the matter — verdict or grade?

    Deliberately NOT via `what_if`: that calls `judge`, and `judge` calls this,
    so the kernel is asked directly. Cheap, and no recursion."""
    v = ev(phi, _kernel(m))
    g = grade(phi, _grade_marking(m))
    for val in (T, F):
        m2 = dict(m); m2[a] = val
        if (ev(phi, _kernel(m2)) != v
                or grade(phi, _grade_marking(m2)) != g):
            return True
    return False


def _joint(phi, m, unv):
    """The grounds that must be filled TOGETHER, when no single one will do.

    Measured 2026-08-19 (`inventory/width/`): for 91-93% of unsettled claims some
    single ground moves the matter, and inquiry is incremental. For the rest it
    is not — and the width goes as high as the number of dirty grounds, 4
    of 4 and 5 of 5 in the hunt. There a one-ground order is worse than none:
    it names a check that provably achieves nothing on its own.

    This does NOT compute the exact width. That search is exponential in the
    number of marks and buys little; what a reader needs is the difference
    between "go check this" and "no single check will move this", and that
    costs two kernel calls per ground.

    (The xor chain was my predicted witness and it was wrong: `p ⊕ q ⊕ r` has
    width 1, because the inner xor collapses to a definite value and the outer
    one is sensitive to the last ground alone. The wide cases are irregular.)

    ГРУНТ, КОТОРОГО В ЗАЯВКЕ НЕТ, В НАРЯД НЕ ИДЁТ (промерено 2026-08-30).
    ZFL позволяет ОБЪЯВИТЬ атом и не употребить его в `assert`; валидатор на
    это не ругается. Живой прогон движка на `xnor(a, c)` с объявленными
    `a, b, c, d` выдавал наряд «a, b, c, d проверить ВМЕСТЕ» — две трети
    работы по грунтам, которые в формуле не встречаются и вердикт сдвинуть
    не могут. Та же семья, что первый рог Менона: функция отвечала верно на
    свой вопрос, а спрашивали её не о том."""
    unv = [a for a in unv if a in _atoms(phi)]
    if _past_count(phi, m):
        # PAST THE OLD COUNT NOTHING IS SAID HERE (2026-11-30, MEASURED: a 3-CNF of 91 clauses over 30 atoms spent
        # 740 s in this function — two exact grades per ground, each exponential in the repeated atoms). Under the
        # grade's budget a grade may be a refusal, and "no single ground moves it" would then rest on refusals:
        # the list is left empty — no claim — rather than said on that ground.
        return []
    if len(unv) < 2:
        return []
    return [] if any(_moves(phi, m, a) for a in unv) else list(unv)


def joint_grounds(phi, marking=None):
    """PUBLIC: the grounds that must be filled TOGETHER, for a kernel AST.

    Exists because the studio needs this and must not recompute it — the judge
    decides, the studio displays. Takes the AST rather than text, since a
    caller that has already parsed should not serialise back and re-parse.

    Returns `[]` when some single ground moves the matter, which is the
    ordinary case (91-93%, `inventory/width/`)."""
    m = _full(phi, marking)
    unv = sorted(a for a, v in m.items() if v == Z)
    return _joint(phi, m, unv)


def joint_sets(phi, marking=None, cap=8):
    """PUBLIC: МИНИМАЛЬНЫЕ наборы грунтов, а не «все сразу».

    `joint_grounds` отвечает грубо: либо «двигает одиночный грунт», либо
    «нужны все». Второй ответ ЗАВЫШАЕТ наряд, когда хватает собственного
    подмножества. Свидетель, найденный перебором 2026-08-30:

        xor(not(and(or(d,a),c)), xnor(d, not(imp(not d, b))))

    ни один грунт в одиночку не двигает, `joint_grounds` велит проверить все
    четыре — а хватает `a` и `c`.

    Возвращает антицепь наборов (ни один не содержит другого) либо `[]`,
    когда достаточно одиночного грунта.

    ЦЕНА НАЗВАНА, А НЕ ЗАМОЛЧАНА. Поиск экспоненциален по числу марок —
    это и есть довод, по которому `_joint` его не делает. Здесь он ограничен
    дважды: считается ТОЛЬКО когда `_joint` уже сказал «нужны все» (6–7%
    случаев, `inventory/width/`), и только при числе марок до `cap`. Свыше
    `cap` возвращается `[]` — то есть «точнее сказать не берусь», а не
    молчаливо неверный ответ."""
    m = _full(phi, marking)
    unv = sorted(a for a, v in m.items() if v == Z and a in _atoms(phi))
    if not _joint(phi, m, unv) or len(unv) > cap:
        return []
    base_v, base_g = ev(phi, _kernel(m)), grade(phi, _grade_marking(m))
    out = []
    for k in range(2, len(unv) + 1):
        for S in itertools.combinations(unv, k):
            if any(set(prev) < set(S) for prev in out):
                continue
            for vals in itertools.product((T, F), repeat=k):
                m2 = dict(m); m2.update(dict(zip(S, vals)))
                if (ev(phi, _kernel(m2)) != base_v
                        or grade(phi, _grade_marking(m2)) != base_g):
                    out.append(S)
                    break
    return [list(S) for S in out]


def _besides(unv, gone):
    """Name what did not matter — without pretending the two are one thing."""
    bits = []
    if unv:
        bits.append(f"the dirty {unv}")
    if gone:
        bits.append(f"the subjectless {gone}")
    return " nor ".join(bits)


def _forgone(text, marking, gone, disp):
    """What declaring a subject ABSENT cost — the audit line that keeps `E`
    from being a trapdoor.

    Asked by the curator 2026-08-19: is this Tarski's move, sending the bullet
    up a level where it cannot be stated? The declaration does come from
    outside the judge, exactly as a boundary does, so the danger is real in its
    practical form — declare `E` on the inconvenient atom and the judge stops
    asking. `zboundary` already answers that shape by printing which excluded
    readings would have CHANGED the verdict. This is the same receipt: restore
    the absent subjects, and report the settlement the declaration removed.

    An `E` that costs a settlement is a heavy claim about the world and should
    be contested on the world. One that costs nothing was never load-bearing.

    BILL ONLY WHAT WAS TAKEN. The first version of this reported the settlement
    a restored subject would reach, and the corpus's own regression refused it:
    on `present ∨ trace` the matter is EARNED already, so a check that "would
    have settled the claim" takes nothing away — the label was lying about
    arithmetic that was right. A claim already terminal without the subject has
    forgone nothing, whatever a restored probe could reach."""
    if disp in ("EARNED", "REFUTED"):
        return []
    restored = {a: (Z if v == E else v)
                for a, v in _full(formalize(text), marking).items()}
    out = []
    for o in what_if(text, restored):
        if o["atom"] in gone:
            out.append({"atom": o["atom"],
                        "would_have": ("settled the claim" if o["settles"] else
                                       "narrowed it")})
    return out


def _no_subject(gone):
    return (f"not established, and it cannot become established: {gone} has no "
            "subject, so there is nothing to verify. The cure is to repair the "
            "claim or withdraw it — and the silence must not be read as an "
            "answer in either direction")


# THE TWO CLASSICAL VERDICTS, named here and nowhere else (renamed 2026-12-31, the curator: everyone read the old names, which
# began with EARNED and REFUTED and ended with "if stable", as earned and refuted). True (false) in
# classical logic, where a dirty atom has one value at all its occurrences; in ZTL settled neither way. The new names CONTAIN the word EARNED and a comma: never test a disposition by startswith / endswith / `in`
# a string, and never split a list of them by commas - ask `side` or `classical_only`.
CLASSICALLY_TRUE = "UNEARNED, CLASSICALLY TRUE"
CLASSICALLY_FALSE = "UNEARNED, CLASSICALLY FALSE"
OLD_NAMES = {"EARNED IF" + " STABLE": CLASSICALLY_TRUE, "REFUTED IF" + " STABLE": CLASSICALLY_FALSE}   # in records before 2026-12-31


def present_name(disposition):
    """The name a disposition has today. Whoever compares a STORED disposition with a recomputed one compares these: a receipt
    signed before 2026-12-31 says the same thing in the old words. What was signed or hashed is never rewritten."""
    return OLD_NAMES.get(disposition, disposition)


def classical_only(disposition):
    """Is this one of the two classical verdicts (true or false classically, earned neither way)? Old names are known."""
    return present_name(disposition) in (CLASSICALLY_TRUE, CLASSICALLY_FALSE)


def side(disposition):
    """Which way a disposition points: T for EARNED and CLASSICALLY TRUE, F for REFUTED and CLASSICALLY FALSE, else None.
    It is a DIRECTION, not a warrant: only EARNED and REFUTED are settled in ZTL."""
    d = OLD_NAMES.get(disposition, disposition)
    return T if d in ("EARNED", CLASSICALLY_TRUE) else F if d in ("REFUTED", CLASSICALLY_FALSE) else None


def judge(text, marking=None, budget=None, search=None, will=None):
    """Triage a claim by its WARRANT, not merely its truth. The verdict alone
    cannot tell 'earned' from 'true-on-credit', nor 'refuted' from 'not yet
    established' — the warranty GRADE does, and it names the weak link.

      EARNED    T under every read of every occurrence (the forced outcome
                is T) — grounded outright.
      REFUTED   F under every read of every occurrence — false regardless of
                the marks.
      UNEARNED, CLASSICALLY TRUE
                not settled read by read, but T in every completion of the
                dirty atoms (every cleaning): true once they are verified,
                to either value; for a claim about the world, if each dirty
                atom stands for one fact at all its
                occurrences (`if_stable` names the repeated ones, which is
                enough; not necessarily the fewest). Verifying settles it.
      UNEARNED, CLASSICALLY FALSE
                the mirror: F in every completion.
      ON CREDIT verdict T now, but some completion makes it F — a
                verification can kill it.
      OPEN      not established — the completions disagree; verify.
      UNSEARCHED not established, and nothing CHECKED says how the completions stand: the claim is past the form
                cap of `zreach` (too many repeated dirty atoms meet at one node) and our searcher `zcdcl`
                brought no evidence within its limit — so neither OPEN nor ON CREDIT, which are statements
                about the completions, may be said. The verdict is still given.
                (Named UNSEARCHED, not UNSETTLED, 2026-11-30, the curator's «да»: QZ's judge uses UNSETTLED for
                "the stable reading settles nothing" — the completions disagree — a different fact.)
      E         not established, and it CANNOT BE: what the claim rests on has
                no subject. Not a fifth kind of ignorance — the same fourth
                corner `znumjudge` has reported since 2026-08-12, arriving here
                by declaration instead of by an empty numeric domain.

    OPEN and E are the distinction the whole of `lab/desc/` was built to
    measure, and the curator's case states it in one line: "the weapon has not
    been identified" is OPEN — the object exists, the question stands, the
    matter proceeds. "No weapon was entered into the case" is E — there is
    nothing to judge on that point, and its silence is not an answer in either
    direction. Under one mark for both, the judge issues a verification order
    that can never be filled.

    This is the sort a plain truth-check and a proof kernel do NOT give: which
    conclusions ride on something dirty, and exactly which link that is.

    `will` = {name: owner} (2027-01-01, the curator) names the dirty atoms that are not facts waiting for a check but
    somebody's decision. It changes NO verdict; it adds the field `will` and takes those names off the list to verify: `_with_will`."""
    r = check(text, marking, budget)
    v, g, unv, gone = (r["verdict"], r["grade"],
                       r["unverified"], r["absent"])
    if g == "hereditary":
        if v == T:
            disp = "EARNED"
            why = (f"grounded; {_besides(unv, gone)} do not matter"
                   if unv or gone else "grounded outright")
        elif v == F:
            disp = "REFUTED"
            why = (f"false regardless of {_besides(unv, gone)}"
                   if unv or gone else "grounded false")
        elif gone and not unv:
            disp, why = "E", _no_subject(gone)
        else:
            disp, why = "OPEN", "not established"
    elif v == T:
        # Still T, and still on credit: the verdict is not the judge's to
        # revise here. What changes is whether the credit can EVER be redeemed.
        disp = "ON CREDIT"
        why = (f"true only on credit — rides the dirty {unv}; "
               "if one flips, the claim can die" if unv else
               f"true only on credit, and the credit CANNOT BE REDEEMED — it "
               f"rides {gone}, which has no subject to verify")
        if unv and gone:
            why += f"; and {gone} cannot be verified at all — no subject"
    elif gone and not unv:
        disp, why = "E", _no_subject(gone)
    else:
        disp = "OPEN"
        why = f"not established — verify {unv} (it could still turn either way)"
        if gone:
            why += f"; {gone} is not on that list — it has no subject"
    # CLASSICALLY TRUE, by completions (2026-10-29, evening; the curator's decision after two cloud reviews). A claim whose
    # forced outcome is undecided (every occurrence read on its own) may still be settled
    # under the STABLE reading, where each atom reads the same at all its occurrences, i.e. in every completion of the
    # dirty atoms by T or F. True in every completion: UNEARNED, CLASSICALLY TRUE; false in every completion: UNEARNED, CLASSICALLY FALSE.
    # The first definition (afternoon) used the grade's refinements, which keep Z among their values, and so tied the
    # label to ZTL's own verdicts on dirty atoms: p -> p was OPEN while ~(p & ~p) was UNEARNED, CLASSICALLY TRUE, though both are
    # true in every completion. MEASURED on the regression pool (14,530 dirty cells; under the old names): EARNED IF STABLE 950 -> 2,440,
    # REFUTED IF STABLE 1,014 -> 1,470; EARNED (2,450) and REFUTED (1,274) are the forced T and F, unchanged.
    # Cost: only REPEATED dirty atoms are enumerated. With them fixed, every other dirty atom occurs once, and on a
    # formula where each atom occurs once the forced outcome is exact (the reads of an atom that occurs once are its
    # completions), so one forced pass per assignment of the repeated atoms decides the rest: 2^r passes, r = repeated.
    phi = formalize(text)
    k = _kernel(_full(phi, marking))
    occ = {}
    _occurrences(phi, occ)
    dirty = [a for a in unv + gone if a in occ]
    repeated = sorted(a for a in dirty if occ[a] > 1)
    lv = r["forced"]
    if_stable, stable = [], None
    if lv == T:
        disp = "EARNED"
        why = (f"true under every read of every occurrence; {_besides(unv, gone)} do not matter"
               if unv or gone else "grounded outright")
    elif lv == F:
        disp = "REFUTED"
        why = (f"false under every read of every occurrence, whatever {_besides(unv, gone)} turn out to be"
               if unv or gone else "grounded false")
    elif (stable := _stable(phi, k, repeated, search))[0] is not None:
        stable, stable_why = stable
        if stable in (T, F):
            if_stable = repeated
            what = "true" if stable == T else "false"
            disp = CLASSICALLY_TRUE if stable == T else CLASSICALLY_FALSE
            # CLASSICAL FIRST (2026-12-22, the curator: "it means true in classical logic; true in ZTL is EARNED alone").
            why = (f"{what} in CLASSICAL logic, NOT {'earned' if stable == T else 'refuted'} in ZTL while {dirty} "
                   f"{'is' if len(dirty) == 1 else 'are'} dirty: {what} whichever value, true or false, each dirty atom has, "
                   f"provided it has one value at all its occurrences (it is enough that {if_stable} do); "
                   f"read each occurrence on its own and it is not established")
    else:
        # Over the cap the grade still decides one direction: a hereditary T (F) is T (F) in every completion —
        # when no constant Z occurs (a constant is read freely, the grade fixes it).
        if disp in ("EARNED", "REFUTED") and not _has_const_z(phi):
            if_stable = repeated
            what = "true" if disp == "EARNED" else "false"
            why = f"{what} in CLASSICAL logic, NOT {disp.lower()} in ZTL while {dirty} {'is' if len(dirty) == 1 else 'are'} dirty; {why}"
            disp = CLASSICALLY_TRUE if disp == "EARNED" else CLASSICALLY_FALSE
        why += (f"; stability not searched: {stable[1]}" + ("; settled by the warranty grade instead" if if_stable else ""))
        # UNSEARCHED, NOT OPEN / ON CREDIT (2026-11-30, the curator's «да»). OPEN says "the completions disagree" and ON
        # CREDIT "some completion makes it F": both are statements about the completions, and here the completions
        # were not searched. A label that would depend on a search not made is replaced by one that says so; the
        # verdict itself (the forward reading) is still given. zfl never sends such a claim (its form cap is below
        # zreach's), so only a direct call of the judge can meet it.
        if not if_stable and disp in ("OPEN", "ON CREDIT"):
            why = (f"not settled, and the completions were not searched ({stable[1]}): the verdict is {v} now; "
                   f"verify {unv} to settle it outright" if unv else
                   f"not settled, and the completions were not searched ({stable[1]}): the verdict is {v} now")
            disp = "UNSEARCHED"
    # EARNED and REFUTED are the forced T and F, nothing else: a hereditary grade without them (only with a
    # constant Z, which no refinement touches) is not a settlement.
    if disp in ("EARNED", "REFUTED") and lv != (T if disp == "EARNED" else F):
        if v == T:
            disp, why = "ON CREDIT", "true only on credit — it rides a constant Z, which no verification resolves"
        elif gone and not unv:
            disp, why = "E", _no_subject(gone)
        else:
            disp, why = "OPEN", "not established"
    # The declaration is billed, always — an absence that removes a settlement
    # is a claim about the world, and must be contestable as one.
    joint = ([] if disp in ("EARNED", "REFUTED", "E", "UNSEARCHED") or classical_only(disp)
             else _joint(phi, _full(phi, marking), unv))
    if joint:
        why += (f"; and NO SINGLE ground moves it — {joint} must be filled"
                f" together, so a one-at-a-time order would be empty work")
    out = {**r, "disposition": disp, "why": why, "joint": joint, "if_stable": if_stable,
           "forgone": _forgone(text, marking, gone, disp) if gone else []}
    return _with_will(out, text, marking, will, budget) if will else out


_WILL_CAP = 6   # wills whose deeds are tried together: 2^6 = 64 passes; past it the deeds are not examined, and it says so


def _with_will(out, text, marking, will, budget=None):
    """W, THE WILL (2027-01-01; the curator: "a parameter that answers true or false, one only does not know when which"; "it belongs
    not in the tables but in the judge"). A dirty atom may be a fact nobody has checked, or a decision somebody has yet to make. The old
    advice, "verify it", is empty for the second: there is nothing there to check.

    WHAT IT MAY SAY, and nothing else. Each line is computed from the same tables, or is the definition of the mark:
      definition   a will may answer anew at every occurrence, so no check settles it; a deed done is a fact and is entered as T or F;
      `powerless`  the claim is EARNED or REFUTED: whatever it answers, each time, the verdict is the same (the forced outcome);
      `promise`    the claim is UNEARNED, CLASSICALLY TRUE or FALSE: these wills occur more than once, and it is enough that each answers the
                   same every time, whatever the answer (they are the wills among `if_stable`);
      `deeds`      for every way the wills in the claim can act: EARNED, REFUTED, or still open because of something else.
    IT CANNOT HELP A CLAIM. Verdict, grade and disposition are those of the plain dirty atom (test_will.py compares them on the whole pool), so to call a
    fact a will does not get the claim through. It does silence the request to check it, which is why the owner is named in every answer.
    Theorems, zero axioms, lean/ZWill.lean: `mark_moves_nothing`, `a_promise_settles`. It says nothing of motives, of who ought to do what, or of
    whether a promise will be kept: `promise` says where a kept one would be enough, and the claim stays unearned."""
    m = dict(marking or {})
    occ = {}
    _occurrences(formalize(text), occ)
    for a, who in will.items():
        if not (isinstance(who, str) and who.strip()):
            raise ValueError(f"will: whose decision is {a!r}? a will has an owner, and it must be named")
        if a not in occ:
            raise ValueError(f"will: {a!r} does not occur in the claim")
        if m.get(a, Z) != Z:
            raise ValueError(f"will: {a!r} is marked {m[a]}: a deed done is a fact, not a will; only a dirty name can be one")
    names = sorted(will)
    facts = [a for a in out["unverified"] if a not in will]
    settled = out["disposition"] in ("EARNED", "REFUTED")
    w = {"owners": {a: will[a].strip() for a in names}, "verify": [] if settled else facts, "powerless": settled,
         "promise": [a for a in out["if_stable"] if a in will] if classical_only(out["disposition"]) else None, "deeds": None}
    whose = ", ".join(f"{a} ({w['owners'][a]})" for a in names)
    one = len(names) == 1
    if settled:
        say = f"{whose}: whatever is decided, and however often it changes, the verdict stands"
    else:
        say = f"{whose}: {'a decision' if one else 'decisions'} still to be made; only the {'deed settles it' if one else 'deeds settle them'}"
        if len(names) <= _WILL_CAP:
            w["deeds"] = []
            for c in itertools.product((T, F), repeat=len(names)):
                f = check(text, {**m, **dict(zip(names, c))}, budget)["forced"]
                w["deeds"].append({**dict(zip(names, c)), "then": "EARNED" if f == T else "REFUTED" if f == F else "still open"})
        else:
            say += f"; what each deed would settle was not examined ({len(names)} wills, the cap is {_WILL_CAP})"
        if w["promise"]:
            also = [a for a in out["if_stable"] if a not in will]
            say += (f"; or a promise is enough: {w['promise']} answered the same every time, whatever the answer"
                    + (f", provided {also} too has one value throughout" if also else ""))
        elif w["promise"] == []:
            say += f"; no promise is needed: each is asked once, and it is enough that {out['if_stable']} has one value throughout"
    why = out["why"].replace(f"verify {out['unverified']}", f"verify {facts}" if facts else "there is nothing to verify")
    w["says"] = say
    return {**out, "why": f"{why}; {say}", "will": w}


def _has_const_z(phi):
    return phi == Z if isinstance(phi, str) else any(_has_const_z(c) for c in phi[1:])


_STABLE_CAP = 16   # repeated dirty atoms enumerated for CLASSICALLY TRUE on the OLD path only (a literal Z in the claim)
_EXACT_REPEATED = 10   # repeated dirty atoms the grade walks exactly with no budget (zfl.MAX_ATOMS, the old gate)


def _past_count(phi, m):
    """More than _EXACT_REPEATED repeated dirty atoms: past what zfl admitted before 2026-11-30, where the grade's exact
    walk is exponential in the count — there the grade takes its budget path and `_joint` says nothing."""
    occ = {}
    _occurrences(phi, occ)
    return sum(1 for a, n in occ.items() if n > 1 and m.get(a, Z) in (Z, E)) > _EXACT_REPEATED


def _stable(phi, k, repeated, search=None):
    """CLASSICALLY TRUE: one value per atom, every completion of the dirty atoms -> (T | F | N, None) or (None, why refused).

    THE CAP IS ON THE FORM, NOT ON THE COUNT (2026-11-30, the curator: «определённые операторы подряд — да, не более
    10 атомов, но в целом и 1000 работает»). The old path (`zread.stable`) enumerated all 2^r completions of the r
    repeated dirty atoms, so it was capped at r <= 16 — MEASURED today, every atom dirty: a conjunction of 20 (x -> x)
    took 11.2 s, 24 more than 60 s, though its conjuncts share nothing. `zreach` enumerates an atom only at the lowest
    node where two branches meet, and refuses aloud past `zreach.CAP` atoms open at ONE node: the same conjunction of
    100 is 0.001 s, while "xor of all atoms <-> xor of all atoms" (every atom meets at the root) is refused by its
    form. The answer is the same set of values: lean/ZReach.lean (zero axioms) — the pass never misses a value — and
    every value it reports carries a witness re-evaluated by `ev`. A literal Z in the claim is outside ZReach's Fm:
    there the old path stands, with its old cap. So does every claim with at most _EXACT_REPEATED repeated dirty atoms —
    the documents zfl admitted before — word for word: on small claims the old path is the cheaper one (MEASURED
    2026-11-30, 200 s of random formulas: worst 0.08 s on it, 0.82 s with zreach on every claim)."""
    if len(repeated) <= _EXACT_REPEATED:
        return zread_stable(phi, k), None
    if not _has_const_z(phi) and all(v in (T, F, Z) for v in k.values()):
        import zreach
        r = zreach.reach(phi, {a: k.get(a, Z) for a in _atoms(phi)}, "completion", max_work=None)
        if "refused" in r:
            got = _stable_by_search(phi, k, search)
            if got[0] is not None:
                return got
            return None, r["refused"] + "; " + got[1]
        vals = r["values"]
        return (T if vals == frozenset((T,)) else F if vals == frozenset((F,)) else N), None
    if len(repeated) <= _STABLE_CAP:
        # classics first, decided in ONE place (zread.stable): one value per atom, every completion
        return zread_stable(phi, k), None
    return None, f"{len(repeated)} repeated dirty atoms exceed the cap of {_STABLE_CAP} (2^{len(repeated)} passes)"


_SEARCH_CONFLICTS = 20000   # the SEARCHER's limit (zcdcl), never a verdict: past it the claim stays UNSEARCHED. A caller
                            # may pass its own (judge(..., search=N)); zfl passes ZFL_SEARCH_CONFLICTS (a public service)


def _stable_by_search(phi, k, limit=None):
    """PAST ZREACH'S FORM, A SEARCH THAT BRINGS ITS OWN EVIDENCE (2026-11-30, the curator: «свой… не хочется сторонне
    зависеть»). `zcdcl` (our conflict-driven solver) asks: can a completion make the claim F? can one make it T? A
    "yes" is a completion, re-evaluated here by `ev`; a "no" is an LRAT certificate, checked here by `zlrat` — the
    Python twin of lean/ZLrat.lean's `check`, whose soundness is proved on the empty axiom list. Only what is CHECKED
    counts: T in every completion (no completion makes it F) -> T; F in every completion -> F; a completion each way
    -> N. A search that hits its limit, or evidence that fails its check, settles nothing: (None, why), and the claim
    stays UNSEARCHED. The rule of 2026-10-09 — search outside, check in ZTL — with the search ours."""
    import zcdcl
    import zlrat
    fixed = {a: v for a, v in k.items() if v in (T, F)}
    found = {}
    for target in (F, T):
        res, ev_or_cert = zcdcl.can_be(phi, fixed, target, max_conflicts=limit or _SEARCH_CONFLICTS)
        if res == "YES":
            m2 = dict(k, **ev_or_cert)
            if ev(phi, {a: m2.get(a, F) for a in _atoms(phi)}) != target:
                return None, "the searcher's completion failed its re-evaluation (a searcher bug: nothing is said)"
            found[target] = True
        elif res == "NO":
            cnf, steps = ev_or_cert
            if not zlrat.check_formula(cnf, steps):
                return None, "the searcher's certificate was rejected by the LRAT check (a searcher bug: nothing is said)"
            return (T if target == F else F), None
        else:
            return None, f"our searcher (zcdcl) stopped at its limit of {limit or _SEARCH_CONFLICTS} conflicts without evidence"
    return N, None


def _occurrences(phi, acc):
    """atom -> number of occurrences (constants are not atoms)"""
    if isinstance(phi, str):
        if phi not in VALUES:
            acc[phi] = acc.get(phi, 0) + 1
    else:
        for s in phi[1:]:
            _occurrences(s, acc)
    return acc


def absence_report(phi, marking=None):
    """PUBLIC: what a DECLARED absence costs, for a kernel AST.

    Same reason as `joint_grounds`: the studio must display this, not compute
    it. Goes through `judge` on the judge's own rendering of the AST, which
    round-trips exactly (`_show` and `formalize` are the same module's pair).

    Returns the absent grounds, the disposition, and the BILL — which
    settlement the declaration removed. The bill is the guard that keeps a
    declaration of absence from being a trapdoor."""
    r = judge(_show(phi), marking)
    return {"absent": r["absent"], "forgone": r["forgone"],
            "disposition": r["disposition"], "why": r["why"]}


def load_claims(path):
    """Read a stream of claims from a file. One per line:

        label :: formula :: marks        (marks optional; unlisted atoms = Z)

    The field separator is '::', NOT '|' — '|' is the OR operator and must be
    free to appear inside a formula. '#' starts a comment; blank lines are
    skipped. Marks are `atom=T` / `atom=F` tokens, space-separated. Returns
    [(label, text, marking), ...]."""
    claims = []
    for raw in open(path, encoding="utf-8"):
        line = raw.split("#", 1)[0].strip()
        if not line:
            continue
        parts = [p.strip() for p in line.split("::")]
        if len(parts) < 2 or not parts[1]:
            raise ValueError(f"claim needs 'label :: formula [:: marks]': {raw!r}")
        marking = {}
        for tok in (parts[2].split() if len(parts) >= 3 else []):
            if "=" in tok:
                k, v = tok.split("=", 1)
                # an unknown mark was dropped here in silence, and the atom
                # went on as Z; now the line says what it cannot read
                marking[k] = _read_mark(k, v)
        claims.append((parts[0], parts[1], marking))
    return claims


DISPOSITIONS = ("EARNED", CLASSICALLY_TRUE, "ON CREDIT", "OPEN", "UNSEARCHED", CLASSICALLY_FALSE, "REFUTED", "E")


def ledger(claims):
    """Judge a whole stream and bucket it by disposition. `claims` is an
    iterable of (label, text, marking). Returns {'rows': [...], 'buckets':
    {disposition: [label, ...]}}."""
    rows, buckets = [], {d: [] for d in DISPOSITIONS}
    for label, text, mk in claims:
        r = judge(text, mk)
        r["label"] = label
        rows.append(r)
        buckets[r["disposition"]].append(label)
    return {"rows": rows, "buckets": buckets}


def what_if(text, marking=None):
    """The actionable half of the judge: for each still-dirty link, what
    verifying it would do to the claim. Returns [{atom, if_T, if_F, settles}],
    where `settles` means BOTH outcomes are terminal (EARNED/REFUTED) — i.e.
    checking that link resolves the claim whichever way it turns.

    An atom declared to have NO SUBJECT never appears here. Probing it would
    ask what happens 'if the weapon turns out to carry the trace' when no
    weapon was entered — a question with no procedure behind it. The list is
    an order to be filled, so an order that cannot be filled is not issued."""
    base = check(text, marking)
    known = {k: v for k, v in _full(formalize(text), marking).items() if v != Z}
    terminal = {"EARNED", "REFUTED"}
    out = []
    for a in base["unverified"]:
        d_t = judge(text, {**known, a: T})["disposition"]
        d_f = judge(text, {**known, a: F})["disposition"]
        out.append({"atom": a, "if_T": d_t, "if_F": d_f,
                    "settles": d_t in terminal and d_f in terminal})
    return out


def next_check(text, marking=None):
    """Recommend which dirty link to check next: one that settles the
    claim either way if possible, otherwise one that can settle it in at least
    one direction, otherwise the first open link. Returns the what_if entry, or
    None if there is nothing left to verify.

    `None` now carries three different situations, and the caller must not read
    them alike: everything relevant is settled, OR what the claim rests on has
    no subject and no amount of checking will reach it, OR the matter is already
    decided hereditarily and further checking cannot move it. The disposition
    tells which — `E` for the second, `EARNED`/`REFUTED` for the third — and
    `judge(...)["why"]` names the cure, which for `E` is to REPAIR the claim
    rather than verify anything.

    THE THIRD CASE WAS A DEFECT UNTIL 2026-08-19, and Meno found it. This
    returned an order whenever a dirty atom EXISTED, not when one was
    worth checking, so `p ∧ q` with `p = F` — verdict F, grade hereditary,
    disposition REFUTED, the matter closed — still sent the reader off to
    verify `q`. Measured before it was fixed (`lab/meno/`): 27% of settled
    cells over the depth-2 pool, 30% over a random depth-4 sample. Meno's first
    horn says you cannot search for what you know; the judge was doing exactly
    that, and printing it as an instruction."""
    if judge(text, marking)["disposition"] in ("EARNED", "REFUTED"):
        return None
    opts = what_if(text, marking)
    if not opts:
        return None
    terminal = {"EARNED", "REFUTED"}
    settling = [o for o in opts if o["settles"]]
    partial = [o for o in opts if not o["settles"]
               and (o["if_T"] in terminal or o["if_F"] in terminal)]
    return (settling or partial or opts)[0]


def _read(op, va, vb, vj):
    if vj == T:
        return f"glued: the {op}-claim is earned ({va} {op} {vb} = T)"
    if Z in (va, vb):
        return (f"not glued: a mark reached the join ({va} {op} {vb} = {vj}); "
                f"nothing spoke against, something is dirty")
    return f"not glued: {va} {op} {vb} = {vj} — the {op}-claim is not met"


# ------------------------------------------------------------------- display
def _print_check(r):
    print(f"    {r['formula']}   →   {r['verdict']}   ({r['grade']})")
    print(f"      marking: {r['marking']}"
          + (f"   unverified: {r['unverified']}" if r['unverified'] else ""))


def _print_judge(r):
    print(f"    {r['formula']}   →   {r['verdict']}  ({r['grade']})   "
          f"[{r['disposition']}]")
    print(f"      {r['why']}")


def _print_whatif(text, marking):
    r = judge(text, marking)
    _print_judge(r)
    nc = next_check(text, marking)
    if nc is None:
        print("      settled — nothing left to verify" if not r["absent"]
              else f"      NO ORDER ISSUED — {r['absent']} has no subject; "
                   f"there is nothing to go and check")
        _print_forgone(r)
        return
    for o in what_if(text, marking):
        star = " ⇐ check this next" if o["atom"] == nc["atom"] else ""
        tag = "settles" if o["settles"] else "narrows"
        print(f"      verify {o['atom']:12s} →  T: {o['if_T']:9s} "
              f"F: {o['if_F']:9s} ({tag}){star}")
    _print_forgone(r)


def _print_forgone(r):
    for f in r.get("forgone", []):
        print(f"      COST OF THE DECLARATION: had {f['atom']} had a subject, "
              f"checking it would have {f['would_have']}")


def _print_join(r):
    if r.get("status") == "REFUSED":
        print(f"    REFUSED — {r['reason']}"); return
    print(f"    left  {r['left']['formula']} → {r['left']['verdict']}")
    print(f"    right {r['right']['formula']} → {r['right']['verdict']}")
    print(f"    glue by {r['operator']}:  {r['joined_formula']} → "
          f"{r['verdict']}  ({r['grade']})")
    print(f"      {r['reading']}")


def _repl():
    print("ztljudge — check <formula> [| p=T q=F] · judge <formula> [| marks] "
          "· whatif <formula> [| marks] · join <A> ~ <B> ~ <op> [| marks] "
          "· quit")
    while True:
        try:
            line = input("ztl> ").strip()
        except (EOFError, KeyboardInterrupt):
            print(); break
        if not line or line in ("quit", "exit"):
            break
        body, _, mtext = line.partition("|")
        marking = {}
        for tok in mtext.split():
            if "=" in tok:
                k, v = tok.split("=", 1)
                if v.upper() in VALUES:
                    marking[k] = v.upper()
        try:
            if body.startswith("check "):
                _print_check(check(body[6:].strip(), marking))
            elif body.startswith("judge "):
                _print_judge(judge(body[6:].strip(), marking))
            elif body.startswith("whatif "):
                _print_whatif(body[7:].strip(), marking)
            elif body.startswith("join "):
                parts = [p.strip() for p in body[5:].split("~")]
                if len(parts) != 3:
                    print("    usage: join <A> ~ <B> ~ <op>")
                else:
                    _print_join(join(parts[0], parts[1], parts[2], marking))
            else:
                print("    say 'check ...' or 'join A ~ B ~ op'")
        except ValueError as e:
            print(f"    formalize error: {e}")


# ---------------------------------------------------------------------------
if __name__ == "__main__":
    if "-i" in sys.argv:
        _repl(); sys.exit()

    print("=" * 76)
    print("ztljudge — a closed tool over the ZTL core: check, check, join")
    print("=" * 76)

    print("\n1. hand it one formula — it is formalized and checked:")
    _print_check(check("p -> q", {"p": T, "q": T}))

    print("\n2. hand it a second — checked on its own:")
    _print_check(check("~r", {"r": F}))

    print("\n3. hand it both and an operator — glued, with a report:")
    _print_join(join("p -> q", "~r", "∧", {"p": T, "q": T, "r": F}))

    print("\n4. one ground left dirty — the mark reaches the join:")
    _print_join(join("p", "q", "∧", {"p": T}))                 # q left Z

    print("\n5. the same two, a different operator — glued this time:")
    _print_join(join("p", "q", "∨", {"p": T}))                 # q left Z

    # honest self-check on the worked cases
    assert check("p -> q", {"p": T, "q": T})["verdict"] == T
    assert check("~r", {"r": F})["verdict"] == T
    assert join("p -> q", "~r", "∧", {"p": T, "q": T, "r": F})["glued"]
    _mark = join("p", "q", "∧", {"p": T})                       # q = Z
    assert _mark["right"]["verdict"] == Z and not _mark["glued"]
    assert join("p", "q", "∨", {"p": T})["verdict"] == T        # ∨ needs one
    # grade must be MEANINGFUL — regression guard for the Z→'M' translation
    # zverify's mark dialect needs. Without it every grade reads 'hereditary';
    # in particular the dangerous greedy T of ¬¬p (dies at p:=F) would be
    # mislabelled the safest grade instead of until-verification.
    assert check("~~p", {})["grade"] == "until-verification"    # the dangerous T
    assert check("b", {})["grade"] == "until-verification"      # a bare mark
    assert check("p & q", {"p": T, "q": T})["grade"] == "hereditary"  # grounded
    # the warrant judge and its actionable half
    assert judge("p & q", {"p": T, "q": T})["disposition"] == "EARNED"
    assert judge("~~p", {})["disposition"] == "ON CREDIT"       # T on credit
    _nc = next_check("p & q", {"p": T})                         # q still Z
    assert _nc["atom"] == "q" and _nc["settles"]                # checking q ends it
    assert not next_check("a & b", {})["settles"]               # one of two: narrows
    # ---- the fourth corner, reached by declaration (2026-08-19)
    print("\n  NO SUBJECT vs DIRTY — the two silences")
    _CASE = "weapon_carries_trace & suspect_was_present"
    for _label, _mk in (
            ("the weapon has not been identified",
             {"suspect_was_present": T}),
            ("no weapon was entered into the case",
             {"suspect_was_present": T, "weapon_carries_trace": E})):
        print(f"    {_label}")
        _print_whatif(_CASE, _mk)
    # the verdict is the SAME in both — E is not a value of the logic
    assert (judge(_CASE, {"suspect_was_present": T})["verdict"]
            == judge(_CASE, {"suspect_was_present": T,
                             "weapon_carries_trace": E})["verdict"] == F)
    # what differs is the disposition and the order
    assert judge(_CASE, {"suspect_was_present": T})["disposition"] == "OPEN"
    _r = judge(_CASE, {"suspect_was_present": T, "weapon_carries_trace": E})
    assert _r["disposition"] == "E" and _r["absent"] == ["weapon_carries_trace"]
    assert _r["unverified"] == []                # absent is NOT dirty
    # THE FIX ITSELF: no order is issued that could not be filled
    assert next_check(_CASE, {"suspect_was_present": T})["atom"] \
        == "weapon_carries_trace"
    assert next_check(_CASE, {"suspect_was_present": T,
                              "weapon_carries_trace": E}) is None
    # Meno's first horn: no order on a matter already decided (2026-08-19).
    assert judge("p & q", {"p": F})["disposition"] == "REFUTED"
    assert next_check("p & q", {"p": F}) is None       # q is dirty and moot
    assert next_check("p | q", {"p": T}) is None       # earned; nothing to seek
    # ...and Meno's residue: claims where NO single ground moves anything, so a
    # one-at-a-time order is empty work. Measured in inventory/width/: 6-7% of
    # unsettled cells, and the width reaches the number of grounds.
    assert judge("p ^ q", {})["joint"] == ["p", "q"]
    assert judge("p = q", {})["joint"] == ["p", "q"]
    assert judge("p & q", {})["joint"] == []          # here one ground does move it
    print("\n  THE WIDTH OF AN INQUIRY — where step-by-step is not possible")
    for _t in ("p & q", "p ^ q"):
        _w = judge(_t, {})
        print(f"    {_t:8} {_w['disposition']:6} joint={_w['joint']}"
              + ("   one ground at a time works" if not _w["joint"]
                 else "   no single ground moves it"))
    # and a case that stands on OTHER grounds is untouched by the absence
    _stands = judge("suspect_was_present | weapon_carries_trace",
                    {"suspect_was_present": T, "weapon_carries_trace": E})
    assert _stands["disposition"] == "EARNED"
    print("    a missing subject halts its own predicate, never the matter:")
    print(f"    'present ∨ trace' with the weapon absent → "
          f"{_stands['disposition']}")
    # THE DECLARATION IS BILLED — the guard against E as a trapdoor. Asked by
    # the curator: is this Tarski, sending the bullet up a level? It is not,
    # while the level-shift prints what it took away.
    assert _r["forgone"] == [{"atom": "weapon_carries_trace",
                              "would_have": "settled the claim"}]
    # ...and takes NOTHING when the matter already stands: the first draft of
    # this receipt billed a settlement here too, and this line refused it.
    assert _stands["forgone"] == []
    print(f"    and the declaration is billed: {_r['forgone'][0]['would_have']}"
          f" — while on standing grounds it costs {_stands['forgone']}")
    # ---- the second register, measured against an honest probe
    print("\n  THE FORCED COLUMN — pause told from denial, and which holes "
          "matter")
    from ztime import depth2_pool
    cells = covered = extra = 0
    for phi in depth2_pool():
        for va in (T, F, Z):
            for vb in (T, F, Z):
                m = {"p": va, "q": vb}
                lv, lab = _forced(phi, m)
                if lv != N:
                    continue
                probe = set()
                for a in ("p", "q"):
                    if m[a] != Z:
                        continue
                    for val in (T, F):
                        m2 = dict(m)
                        m2[a] = val
                        if _forced(phi, m2)[0] != lv:
                            probe.add(a)
                            break
                cells += 1
                covered += (probe <= lab)
                extra += bool(lab - probe)
    print(f"    pending cells checked: {cells}")
    print(f"    label covered every load-bearing hole: {covered}")
    print(f"    label also named an innocent one: {extra}")
    assert covered == cells and cells > 10000
    # ...and the same probe against the register that SIGNS. `pending` sits one
    # column from the greedy verdict, so it had better cover that too — proved
    # in `receipt_complete_greedy`, guarded here so the claim cannot rot.
    gcells = gmiss = 0
    for phi in depth2_pool():
        for va in (T, F, Z):
            for vb in (T, F, Z):
                m = {"p": va, "q": vb}
                if Z not in (va, vb):
                    continue
                gv = ev(phi, m)
                lab = _forced(phi, m)[1]
                for a in ("p", "q"):
                    if m[a] != Z:
                        continue
                    for val in (T, F):
                        m2 = dict(m); m2[a] = val
                        if ev(phi, m2) != gv and a not in lab:
                            gmiss += 1
                gcells += 1
    print(f"    greedy cells with a hole: {gcells}   receipt missed: {gmiss}")
    assert gmiss == 0 and gcells > 5000
    for m in ({"paid": T, "delivered": Z, "refunded": T},
              {"paid": T, "delivered": Z, "refunded": F},
              {"paid": F, "delivered": Z, "refunded": F}):
        r = judge("(paid & delivered) | refunded", m)
        print(f"    {str(m):50} {r['disposition']:8} forced={r['forced']} "
              f"unverified={r['unverified']} pending={r['pending']}")
    assert judge("(paid & delivered) | refunded",
                 {"paid": T, "delivered": Z, "refunded": T})["pending"] == []
    assert judge("(paid & delivered) | refunded",
                 {"paid": T, "delivered": Z,
                  "refunded": F})["pending"] == ["delivered"]
    print("    the hole is in all three lines and worth filling in one.")
    print("    `unverified` lists every hole; `pending` lists the ones that")
    print("    still hold the answer up — a SAFE candidate list, never")
    print("    missing a load-bearing hole and sometimes naming an extra.")
    print("    (The draft that called this 'carriers for free in one pass'")
    print("    was corrected by the measurement above, not by argument.)")
    print("\n  ZTLJUDGE GREEN — formalize · check · check · join · judge · "
          "whatif, over an unchanged core; and a second register beside the "
          "verdict, telling a pause from a denial.")
