# -*- coding: utf-8 -*-
"""
Unified ZTL regression runner: all stands + Lean.
Exit 0 = all green. Key markers are checked against the output.
"""

import os
import subprocess
import sys

STANDS = [
    ("ztl.py",         ["axiom NOT(Z) = F"]),
    # МАЯК ПЕРЕПИСАН ВМЕСТЕ С ПРИБОРОМ 2026-09-18: прежний ждал строку
    # "alive 12, fallen 14", а она читалась реестром потерь. Числа те же,
    # рамка другая — на грязном атоме ZTL даёт 12 законов, классика ноль.
    ("audit.py",       ["lets you use 12 of them", "use NONE"]),
    # Маяк переписан 2026-09-19 вместе с прибором: прежний ждал "alive 12,
    # fallen 2" — та же рамка потерь, что была у audit.py. Числа те же.
    ("entailment.py",  ["Rules total: 12 usable on a marked premise, 2 refused"]),
    ("tableau.py",     ["ALL decisions coincided"]),
    ("quantifiers.py", ["UI rule", "✗ ¬∃ ⊨ ∀¬"]),
    ("tableau_fo.py",  ["ALL decisions coincided"]),
    ("paradoxes.py",   ["No fixed point"]),
    ("fixedpoint.py",  ["NON-monotone", "quarantine: {λ}"]),
    ("expeditions.py", ["HYPOTHESIS CONFIRMED TOTALLY"]),
    ("crocodile.py",   ["THE DEAL DOES NOT EARN TRUTH"]),
    ("zsets.py",       ["merging not earned"]),
    ("reals.py",       ["apartness earned by t=1"]),
    ("zfuncs.py",      ["even id is not certified"]),
    ("zarith.py",      ["EARNED zero"]),
    ("zprob.py",       ["ZTL verdict: Z"]),
    ("ztlnetwork.py",  ["ZTLNETWORK GREEN", "joint unknown: 1 − N·p/(f+1), attained"]),
    ("inventory/py311_fstrings.py", ["PY311 FSTRINGS GREEN"]),
    ("inventory/zgrade_bridge.py", ["ZGRADE BRIDGE GREEN", "a wrong one refused"]),
    ("inventory/zimplicit_lean_bridge.py", ["ZIMPLICIT LEAN BRIDGE GREEN", "the kernel refuses"]),
    ("inventory/zsystem_lean_bridge.py", ["ZSYSTEM LEAN BRIDGE GREEN", "the kernel refuses"]),
    ("inventory/zbound_lean_bridge.py", ["ZBOUND LEAN BRIDGE GREEN", "the kernel refuses"]),
    ("inventory/zdetective_lean_bridge.py", ["ZDETECTIVE LEAN BRIDGE GREEN", "caught"]),
    ("inventory/zbackward_lean_bridge.py", ["ZBACKWARD LEAN BRIDGE GREEN", "caught"]),
    ("test_zplan.py", ["ZPLAN GREEN", "plans compared with the independent listing: 94 of 94"]),
    ("test_root_answers.py", ["ROOT ANSWERS GREEN", "37 checks, 0 failed"]),
    ("inventory/zplan_lean_bridge.py", ["ZPLAN LEAN BRIDGE GREEN", "caught", "the kernel refuses"]),
    ("inventory/zdiagnose_lean_bridge.py", ["ZDIAGNOSE LEAN BRIDGE GREEN", "caught"]),
    ("inventory/zpassport_lean_bridge.py", ["ZPASSPORT LEAN BRIDGE GREEN", "caught"]),
    ("inventory/zfl_inline_lean_bridge.py", ["ZFL INLINE LEAN BRIDGE GREEN", "caught"]),
    ("inventory/zinputsubst_lean_bridge.py", ["ZINPUTSUBST LEAN BRIDGE GREEN", "caught"]),
    ("inventory/zhull_lean_bridge.py", ["ZHULL LEAN BRIDGE GREEN", "caught"]),
    ("inventory/zmodal_lean_bridge.py", ["ZMODAL LEAN BRIDGE GREEN", "caught"]),
    ("inventory/zquad_bridge.py", ["ZQUAD BRIDGE GREEN", "caught"]),
    ("inventory/zparse_roundtrip.py", ["ZPARSE ROUNDTRIP GREEN", "come back different"]),
    ("inventory/zlogexact_lean_bridge.py", ["ZLOGEXACT LEAN BRIDGE GREEN", "caught"]),
    ("inventory/zseries_bridge.py", ["ZSERIES BRIDGE GREEN", "caught"]),
    ("inventory/zsturm_lean_bridge.py", ["ZSTURM LEAN BRIDGE GREEN", "caught"]),
    ("inventory/zseries_interval_bridge.py", ["ZSERIES INTERVAL BRIDGE GREEN", "caught"]),
    ("inventory/znaive_lean_bridge.py", ["ZNAIVE LEAN BRIDGE GREEN", "caught"]),
    ("zswarm_bounds.py", ["SWARM BOUNDS GREEN", "c(k) BY DYNAMIC PROGRAMMING = BRUTE FORCE"]),
    ("zfrechet.py",    ["144 cells, 0 differ", "ZFRECHET: interval logic sits on ZTL with no verdict moved."]),
    ("zdegree.py",     ["6480 formula-marking-mode cases equal the enumeration",
                        "ZDEGREE GREEN — every end proved twice: a distribution that attains it, a dual that bounds it"]),
    ("zfrechet_tables.py", ["156 of 156 single-cell flips caught",
                            "ZFRECHET TABLES: every published table of ZTL is the projection of the degrees, the composed ones node by node."]),
    ("zmodal.py",      ["threshold coincided"]),
    ("zrussell.py",    ["facts grounded: 8 of 9"]),
    ("zverify.py",     ["hereditary without sound: 0", "THE GRADES SEPARATE",
                        "revocations or grade losses: 0",
                        "invariant under EVERY single verification: True"]),
    ("zcombine.py",    ["✓ on all cases"]),
    ("zalgebra.py",    ["ZTL IS ALGEBRAIZABLE", "✓ DDT two-way, total",
                        "512 of 512"]),
    ("zinterp.py",     ["✓ INTERPOLATION HOLDS, total on the pool"]),
    ("zsequent.py",    ["✓ CUT IS ADMISSIBLE (semantic cut elimination), total"]),
    ("zcutelim.py",    ["E55 GREEN"]),
    ("zheredtaut.py",  ["E57 GREEN"]),
    ("zwidthhard.py",  ["E58 GREEN"]),
    ("zreceipthard.py", ["E59 GREEN"]),
    ("zlabelexactdef.py", ["E60 GREEN"]),
    ("zreconverge.py",  ["E61 GREEN"]),
    ("znumprice.py",    ["E62 GREEN"]),
    # a name is one number across the whole claim (the curator's word, 2026-09-24)
    ("test_numeric_names.py", ["NUMERIC NAMES GREEN"]),
    ("test_signs.py", ["SIGNS GREEN"]),
    ("test_numbers_need_values.py", ["NUMBERS NEED VALUES GREEN"]),
    ("test_quadratic.py", ["QUADRATIC GREEN"]),
    ("test_solver_logic.py", ["SOLVER LOGIC GREEN"]),
    ("test_solver_provenance.py", ["SOLVER PROVENANCE GREEN"]),
    ("test_bound_products.py", ["BOUND PRODUCTS GREEN"]),
    ("test_unknown_marks.py", ["UNKNOWN MARKS GREEN"]),
    ("test_multilinear.py", ["MULTILINEAR GREEN"]),
    ("test_higher_degree.py", ["HIGHER DEGREE GREEN"]),
    ("test_catalogue_equations.py", ["CATALOGUE EQUATIONS GREEN"]),
    ("test_int_refine.py", ["INT REFINE GREEN"]),
    ("test_redteam_numeric.py", ["REDTEAM NUMERIC GREEN"]),
    ("test_judge_perf.py", ["JUDGE PERF GREEN"]),
    ("test_redteam_logic.py", ["REDTEAM LOGIC GREEN"]),
    ("test_judge_worst.py", ["JUDGE WORST GREEN"]),
    ("test_form_cap.py", ["FORM CAP GREEN"]),
    ("test_zcdcl.py", ["ZCDCL GREEN"]),
    # 2026-11-23: was outside the gate, and its denominator went to 0 at 8ec20e9 (2026-11-09) unseen for two weeks.
    # The count of checks is in the marker so a test that silently drops out is also caught.
    ("test_guard_split.py", ["СТОРОЖ ЗЕЛЁНЫЙ — 8 проверок"]),
    ("test_zfl_inline_definitions.py", ["INLINE DEFINITIONS GREEN — 25 checks"]),   # 2026-11-24: a defined row does not identify occurrences
    ("test_znum_gap.py", ["STRICT BOUND GREEN — "]),   # 2026-11-24: a strict bound is a witnessed gap (zgap.py)
    ("test_znumjoint.py", ["ZNUMJOINT: all "]),   # 2026-12-17: comparisons sharing quantities read together (Penrose triangle)
    ("test_znumjointsearch.py", ["ZNUMJOINTSEARCH: all "]),   # 2026-12-24: the same reading past the cap of 6, by search with checked evidence
    ("test_floor_limit.py", ["FLOOR LIMIT GREEN — "]),   # 2026-11-24: a floor limit is a mark with its reason, never E
    ("test_intwords.py", ["INTWORDS GREEN — "]),   # 2026-11-24: idiv mod dvd fact choose, the twin of VR/Numbers/Division.lean
    ("test_zlogexact.py", ["LOGEXACT GREEN — "]),   # 2026-11-24: exact logarithms of rationals at pinned points
    ("test_zsummation.py", ["SUMMATION GREEN — "]),   # 2026-11-25: the summation method as a dirty parameter
    ("test_zsummation_finite.py", ["test_zsummation_finite: "]),   # 2026-11-25: finite sums, closed forms vs direct
    ("test_poly_identity.py", ["test_poly_identity: "]),   # 2026-11-25: an exact polynomial identity decides ==
    ("test_intwords_more.py", ["INTWORDS MORE GREEN — "]),   # 2026-11-25: gcd lcm fib totient isprime floor ceil
    ("test_znaive_hinnion.py", ["ZNAIVE HINNION GREEN — "]),   # 2026-11-25: Hinnion's EXT refutation, blocked at identity
    ("test_redteam_uncovered.py", ["GREEN: nothing found"]),
    # Поставлен 2026-09-19: CLASSIC-VS-ZTL.md год носила число «1263 из 2924»
    # без определения и без прогона, и оно занижало результат на двадцать
    # пунктов. Сторожим ОБА чтения, чтобы подмена узкого широким не повторилась.
    ("marksens.py",    ["MARK SENSITIVITY GREEN", "1840 of 2924", "1263 of 2924",
                        "10 compounds need BOTH marks"]),
    # Поставлен 2026-09-19 вместе с рамкой 2.0.0 «классика на проверенном,
    # решение на грязном»: каждое число этой рамки — 588 = 588 и одно
    # множество, 26 законов = 12 + 14 опровергнуты и 0 нерешённых, умолчание
    # «:= ложь» = внешний Бочвар на 45 из 45, 7 и 8 клеток, сток с двумя
    # пропусками и отсутствие консервативного умолчания — сторожится ЗДЕСЬ,
    # а не в приватной копии рядом со статьёй: прибор, не позванный из батареи,
    # назавтра молча расходится с текстом.
    ("publications/ztl/core_logic_checks.py",
     ["CORE CHECKS GREEN", "classical 588 validities, ZTL 588",
      "the two sets are EQUAL", "ALL 26 hold on verified data",
      "12 hold on a marked atom", "undecided outcomes: 0",
      "0 of 45 cells differ", "ZTL vs external Bochvar: 7 cells",
      "ZTL vs the substitution: 8 cells", "ZTL 212 validities, Bochvar 548",
      "both PASS", "no uniform default is conservative", "1840 of 2924"]),
    ("zfo.py",         ["ALL verdicts cross-checked ✓", "guarded drinker"]),
    ("zeq.py",         ["ZEQ GREEN", "grounded: T total; marked: Z total",
                        "0 violations of 24 licensed substitutions"]),
    ("zdesc.py",       ["ZDESC GREEN", "a thing exists iff it is self-identical",
                        "ZTL is NOT supervaluational"]),
    ("zmodid.py",      ["ZMODID GREEN", "Kripke recovered",
                        "a name is rigid ⟺ it denotes"]),
    ("zeps.py",        ["ZEPS GREEN", "the choice term denotes exactly",
                        "the empty choice is the mark"]),
    ("zpassport.py",   ["✓ STIPULATION THEOREM: total",
                        "parity cross-check: 62 of 62 ✓"]),
    ("test_passport_period.py", ["PASSPORT-PERIOD GREEN", "9 OK, 0 FAIL"]),
    # tool/ split out to the introspect + ztlstudio repos (2026-09-13). Only
    # the ZFL language's own stands travel with zfl, now at the repo root; the
    # studio/analyzer stands live in their own repos' gates.
    ("test_backread.py",
     ["ЗЕРКАЛО: ЗЕЛЁНОЕ", "24 ок, 0 провал"]),
    ("test_f_locked_shortcut.py",
     ["F-LOCKED SHORTCUT GREEN", "4 OK, 0 FAIL", "расхождений с перебором          : 0"]),
    ("inventory/tau_airline/СТАРШИНСТВО.py",
     ["СТАРШИНСТВО ЗЕЛЁНОЕ", "сокращение не поглощается settles"]),
    ("inventory/path_representation.py",
     ["ДОГОВОР ПРЕДСТАВЛЕНИЯ ЗЕЛЁНЫЙ", "и отсутствие"]),
    # ИЗЪЯТО 2026-09-03: inventory/unexecuted_verification.py и
    # inventory/assurance_incident_001.py + его байт-замороженная фикстура.
    # Оба стояли на объектах, которых в этом репозитории больше НЕТ:
    # подписанный тег входа внешнего потребителя (= e819dec7) и blob
    # 6536d14:tool/warrant_receipt.py исчезли при изъятии имени этого
    # потребителя из истории. Имена изъятого здесь НЕ называются — иначе
    # изъятие отменяется тем самым текстом, который его объясняет. Стенды переехали целиком, подлинными байтами, в
    # ztl-private/СТЕНДЫ-НА-ИЗЪЯТОЙ-ИСТОРИИ/ — там же ПОЧЕМУ-ЗДЕСЬ.md.
    # Эта батарея с тех пор НЕ покрывает ни ASSURANCE-INCIDENT-001, ни
    # перепись неисполненных путей проверки. Число стендов упало на два.
    # test_backoff_429 tests the studio's provider backoff — moved to the
    # ztlstudio repo with providers.py (2026-09-13).
    ("inventory/test_backward.py", ["BACKWARD GREEN", "16 OK, 0 FAIL",
                        "две дороги сошлись на всех 45 клетках"]),
    ("ztljudge.py",     ["ZTLJUDGE GREEN", "over an unchanged core",
                        "a mark reached the join",
                        "label covered every load-bearing hole: 10806",
                        "label also named an innocent one: 1778"]),
    ("zsweep.py",      ["ZSWEEP GREEN", "natural implications, D = {T}   : 6",
                        "D = {T, Z}: 24", "modus ponens, no credit): 72",
                        "keeping the identity law p -> p : 0",
                        "designates T in every cell where truth is FORCED: 1",
                        "realized by some arrow: 28",
                        "no C-extending arrow has both ID and NOCREDIT",
                        "must therefore be NON-TRUTH-FUNCTIONAL"]),
    ("zcontain.py",    ["ZCONTAIN GREEN", "models of the sign-off pair: 0",
                        "3 of 3 numeric claims still judged",
                        "OPEN — verify ['summary_ok']"]),
    ("zledger.py",     ["ZLEDGER GREEN", "divergences: 0",
                        "NEW in ZTL: 0", "classical 16, ZTL 195",
                        "hold with ONE of two verified : 379",
                        "violations: [('Z', 'Z')]"]),
    ("zprove.py",      ["ZPROVE GREEN", "minimum verification bill: 3 atoms",
                        "markings that EARN the antecedent: 125"]),
    ("znum.py",        ["E37 GREEN", "0 revocations",
                        "one thing in the world: m - m over m=[0,9]  ->  (0, 0)",
                        "two acts of measuring : m - m over m=[0,9]  ->  (-9, 9)",
                        "share == 8/3 :  int -> F,  decimal2 -> F,  frac3 -> Z",
                        "not 'document share'",
                        "NO readings at all     k int in [.2,.9]: E",
                        "NO readings, units     5 m == 3 RUB    : E"]),
    ("znumjudge.py",   ["ZNUMJUDGE GREEN", "contest type share:int",
                        "charged to a signature: {'reg-7': 2}",
                        "charged to no one, a pairing: [('area', 'fee')]",
                        "pending=['a <= b', 'ok']"]),
    ("test_param_system.py", ["PARAM SYSTEM GREEN"]),
    ("test_mlin_eq.py", ["MLIN EQ GREEN"]),
    ("test_backward_tree.py", ["BACKWARD TREE GREEN"]),
    ("test_zreach.py", ["ZREACH GREEN", "0 mismatches, 0 refused"]),
    ("test_zjudge2lean.py", ["ZJUDGE2LEAN GREEN"]),     # 2026-11-10: the judge's verdicts emitted as Lean, decide-proved     # 2026-11-09: values reachable, down as fast as up
    ("test_zpy.py", ["ZPY GREEN"]),     # 2026-11-09: ZTL as a layer of Python, for code an AI writes (pilot)
    ("test_certify.py", ["CERTIFY GREEN"]),
    ("test_none.py", ["NONE GREEN"]),
    ("test_zlin.py", ["ZLIN GREEN"]),
    ("zenergy.py", ["ZENERGY GREEN", "bit-identical to the Fraction reference", "batch path:", "pd_ieee_float:", "certify_cases:", "certify_general (second order", "mutation caught", "floating path: 15 random systems", "agrees with the exact interval one 4/4"]),     # 2026-10-31: energy-norm bound, PSD-sum stiffness
    ("test_zintegral.py", ["ZINTEGRAL GREEN"]),
    ("test_zdetective.py", ["ZDETECTIVE GREEN", "105624 cases agree with the enumeration", "of them the result tells something: 0",
                        "3 of 3 caught"]),     # 2027-01-01: looking back from a known result to the dirty inputs
    ("test_zdetective_plan.py", ["ZDETECTIVE PLAN GREEN"]),     # 2027-01-01: what need not be checked when a result is known
    ("test_zdiagnose.py", ["ZDIAGNOSE GREEN", "consistent, no suspect",
                           "the only single-premise diagnosis is the LAW",
                           "unreachable measurement (negative effective neutrino sum): no diagnosis among the premises"]),
    ("test_zseries.py", ["ZSERIES GREEN", "interval enclosures (31 samples each), misses 0",
                         "the other side: >= 0.167 not earned", "moving inner limits: refused, said"]),
    ("test_zfloor_integral.py", ["ZFLOOR INTEGRAL GREEN"]),
    ("test_zsuperpose.py", ["ZSUPERPOSE GREEN"]),
    ("test_zfunc.py", ["ZFUNC GREEN"]),
    ("test_implicit.py", ["IMPLICIT GREEN"]),
    ("test_affine.py", ["AFFINE GREEN"]),
    ("test_lp.py", ["LP GREEN"]),
    ("test_min.py", ["MIN GREEN"]),
    ("test_zcontract.py", ["ZCONTRACT GREEN"]),
    ("test_expcert.py", ["EXPCERT GREEN"]),
    ("test_trigcert.py", ["TRIGCERT GREEN"]),
    ("test_lncert.py", ["LNCERT GREEN"]),
    ("test_atancert.py", ["ATANCERT GREEN"]),
    ("test_ztaylorcert.py", ["ZTAYLORCERT GREEN"]),
    ("test_redteam_taylor.py", ["REDTEAM TAYLOR GREEN"]),
    ("test_zaffinecert.py", ["ZAFFINECERT GREEN"]),
    ("test_zmonocert.py", ["ZMONOCERT GREEN"]),
    ("znumsolve.py",   ["ZNUMSOLVE GREEN", "x in [5, 5]",
                        "a in [6, 6], b in [4, 4]",
                        "solutions dropped by narrowing: 0",
                        "line3 = 1500   provenance: earned",
                        "line3 = 1500   provenance: credit",
                        "age in [11, 13]",
                        "cure ['document total']"]),
    ("zbook.py",       ["ZBOOK GREEN",
                        "census: {'EARNED': 3, 'OPEN': 1, 'E': 1}",
                        "after inv-19 is withdrawn: changed=['c1']",
                        "c3: EARNED -> ON CREDIT",
                        "passport ['UNDERDETERMINED']",
                        "withdraw BOTH of k1's grounds -> k1 ON CREDIT, k2 EARNED",
                        "h6  EARNED  declared   [('x', 'inherited', 'h5')]",
                        "the graph on that pair   : [('h2', 'h3', ['h1'])]",
                        "when every clock runs out: [('p1', 'ON CREDIT'), ('p2', 'ON CREDIT')]",
                        "after they all run out: {'ON CREDIT': 4}",
                        "3 of 6 earned claims stand on",
                        "f2  EARNED  tested=declared   learning=settled expiry=perpetual",
                        "f3  EARNED  tested=documented learning=settled expiry=exposed",
                        "inv-17                 [0, 2]",
                        "plain-deed             [1, 1]   <- zero width: nothing taken on trust",
                        "ASSUMED, and unverifiable: the 4 external names below denote 4 distinct grounds",
                        "if inv-17 and invoice-17 are one paper: 2 + 2 -> 4",
                        "k0  EARNED  tested=documented expiry=perpetual",
                        "trustee-letter       carries     2650   (cost counts 2 claims)",
                        "partner-a-report     carries      300",
                        "RUB        5000", "m2            3",
                        "exposure(inv-17) is empty",
                        "mission.advance  both grounds are authority",
                        "survey.width    both grounds are evidence",
                        "k2  EARNED  tested=declared   expiry=perpetual"]),
    ("znumride.py",    ["ZNUMRIDE GREEN", "mismatches: 0 of 17"]),
    ("zparadox.py", ["E28 GREEN", "PARADOX (0 tables)",
                     "strong liar", "INTRINSIC"]),
    ("bridge.py",      ["ALL ANSWERS COINCIDE"]),
    ("zquasi.py",      ["SUBDIRECTLY IRREDUCIBLE", "= 2 + 512, ALL externals",
                        "NOT a"]),
    # Перепись добавлена в маяки 2026-09-19: publications/delta-intuitionism/delta-intuitionism.md девять
    # недель говорила «15 of 27 classical laws fall», хотя 15 — это сколько
    # ДЕРЖИТ, а опровергнуты 12. Документ не сверял никто, и стенд смотрел
    # мимо — на incomparable и 14 of 14. Теперь оба числа под маяком.
    ("zipc.py",        ["INCOMPARABLE sublogics of classical logic",
                        "Rule verdicts coincide: 14 of 14",
                        "match the canon ✓", "mismatches: 0",
                        "all 27 hold on verified valuations",
                        "15 hold, 12 are refuted with a witness, 0 undecided"]),
    ("zopsets.py",     ["IDENTITY IS TOTALLY EARNABLE", "dedup EARNED",
                        "SOUND about the facts: 0",
                        "hereditary-warranted 0", "ORTHOGONALITY"]),
    ("zchoice.py",     ["mismatches 0", "violations 0 of",
                        "stage verdicts revoked by one revealed bit: 0",
                        "never T", "REDEEMED"]),
    ("zzhegalkin.py",  ["SURVIVES ENTIRELY", "514 = 514",
                        "x⊕x ≡ ⊥ on all three values ✓",
                        "Zhegalkin-as-ring FALLS"]),
    ("finn_reconcile.py", ["znor  == ¬x∩̇¬x  (Finn B3ex,¬ gen) : True",
                        "[znand] == [znor]   : True",
                        "|[znand]|           = 18",
                        "[x̄variant] == [znand]: False"]),
    ("pengine.py",     ["all 9015 one-sentence nets",
                        "0 violations",
                        "grounded without a unique model: 0",
                        "cautious N (1 model, still N): 0",
                        "odd k → 0 solutions (Liar-type)",
                        "truncated Yablo is CONSISTENT"]),
    ("ztime.py",       ["ticks leaving an H-state: 0",
                        "caught waiting (value Z): 0",
                        "ending hereditary: 130",
                        "GENUINE entries into sound-only (predecessor not S): 0",
                        "FULL STRICT LADDER U → S → H: realized, rung by rung."]),
    ("admission/admission.py", ["15 OK, 0 FAIL"]),
    ("admission/test_gate.py", ["GATE GREEN", "12 OK, 0 FAIL"]),
    ("admission/run_vectors.py", ["VECTORS GREEN", "20 OK, 0 FAIL"]),
    ("admission/test_tcc2.py", ["TCC-2 GREEN",
                                      "деонтический тип и отрицание"]),
    ("admission/test_ground_admission.py", ["GROUND ADMISSION GREEN",
                                      "держится на слове"]),
    ("inventory/unwired.py", ["UNWIRED SCAN GREEN",
                              "боевой путь слеп"]),
    # ground_admission split out with the tool (2026-09-13). The ZFL language
    # stands travel with zfl, now at the repo root:
    ("test_warrant_receipt.py", ["WARRANT RECEIPT GREEN",
                                 "несёт канонические байты и отпечаток"]),
    ("test_zfl.py", ["ZFL FOUNDATION GREEN"]),
    ("test_zfl_laws_closed.py", ["ZFL LAWS AND UNCHECKABLE GREEN — 37 checks"]),   # 2026-12-09: laws in degrees; uncheckable
    ("test_zfl_choice.py", ["ZFL CHOICE GREEN — 28 checks"]),   # 2026-12-22: OPEN for want of a choice, not of a check
    ("test_zfl_whose.py", ["ZFL WHOSE GREEN — 234 checks"]),   # 2027-01-01: W, somebody's will: no verdict moves, the advice does
    ("test_will.py", ["17302 cases, two-valued brute force: no verdict moved", "WILL GREEN"]),   # 2027-01-01: the judge's sentences about a will
    ("test_zfl_observed.py", ["ZFL OBSERVED GREEN — 54 checks"]),   # 2027-01-01: the result is known, what were the inputs
    ("test_passport_worlds.py", ["PASSPORT WORLDS GREEN — 4031 checks"]),   # 2027-01-01: a loop under open parents, against an oracle that says by definition what an act can settle
    ("test_zfl_stipulation.py", ["ZFL STIPULATION GREEN — 33 checks"]),   # 2026-12-24: the answer under each stipulation; what_to_check reads the claim the judge read
    ("zfldoc.py", ["ZFL DOC GREEN",
                   "every code the validator raises is documented"]),
    # DROPPED 2026-09-13: tool/test_zfl2.py (its docket cross-check moved to the
    # ztlstudio repo) and usage/car.py + admission/zfl2_gate.py, which depend on
    # v1 files (engine.py / refuter.py / zfl2) removed by migration A — flagged
    # for retire-or-migrate, kept out of the gate until then.
    ("zexpire.py",     ["contentful formulas surviving unrestricted expiry: 0",
                        "the settled deal UNSETTLES",
                        "the verdict SURVIVES the expiry"]),
    ("zderive.py",     ["closure(∅, alive + both loans) = 0 formulas",
                        "yet ZTL-TAUTOLOGIES exist on this pool: 6",
                        "soundness cross-check on the core: 0 violations",
                        "the first measured"]),
    ("zsteps.py",      ["ZSTEPS GREEN", "x = 0 lost", "x = 1 gained", "caught"]),
    ("znaive.py",      ["ZNAIVE GREEN", "Het∈Het PARADOX", "mallorys UNDERDETERMINED", "u2 PARADOX",
                         "random universes checked", "sabotage caught: OPEN", "sabotage caught: every dirty"]),
    ("dilemmas/quantum_pair.py",
                       ["EVERY local address is empty",
                        "SINGLET REACHED (round 3)",
                        "the singlet line",
                        "violations 0"]),
    ("vrg/epoch_artifact.py",
                       ["(T, ALLOW_EXECUTION, hereditary)",
                        "evidence_expire => (Z, DENY, until-",
                        "revoke => fresh=F => (F, DENY, hereditary)",
                        "REJECTED: verify(fresh:=T) carries no source_reference"]),
    ("pssl/grounds.py", ["LEG 1 GREEN", "P1 HOLDS", "P2 HOLDS",
                         "calibration vs lean/QuantumWitness.lean: AGREE"]),
    ("pssl/arrow_control.py", ["Q1 HOLDS", "TACK 2a GREEN",
                               "none can succeed"]),
    ("pssl/family.py", ["THREE ZEROS THAT ARE NOT TIER C", "TACK 2b GREEN", "Q2 — Ł3 HAS the deduction theorem : FAILS",
                        "BOTH halves        : classical, intuitionistic",
                        "keeps DT, no MP    : LP"]),
    ("pssl/invariants.py", ["LEG 5 GREEN", "The trade is NOT a law of the space",
                            "across the extended eight : FAILS"]),
    ("pssl/census.py", ["CENSUS GREEN", "Our eight are RARE in their own space"]),
    ("pssl/ztl_signature.py", ["SIGNATURE GREEN", "uniform: True",
                               "NEVER appears"]),
    ("pssl/ztl_vs_k3.py", ["ZTL vs K3 GREEN", "They are INCOMPARABLE",
                           "hypothesis refuted, leg-3 artifact corrected"]),
    ("pssl/distance.py", ["LEG 3 GREEN", "R1 (kind predicts proximity) : FAILS",
                          "{CPC, IPC, LP, Ł3}", "DEPTH-1 POOL ARTIFACT"]),
    ("pssl/apartness.py", ["TACK 2c GREEN", "every pair carries a receipt",
                           "classical | LP  —  p, ¬p ⊨ q  (rule/arity 2)"]),
    ("pssl/kripke.py", ["KRIPKE CROSS-CHECK GREEN",
                        "definitive bugs (prover says ⊢, model refutes) : 0",
                        "14-rule battery : agree 14 / 14"]),
    ("conformance/judge_table.py", ["JUDGE TABLE GREEN",
                                    "cases swept: 184,320",
                                    "Every one of them from INCOMPARABLE UNITS",
                                    "MATCHES the stored table"]),
    ("conformance/judge_table_three.py", ["JUDGE TABLE GREEN",
                                          "cases swept: 139,968",
                                          "MATCHES the stored table"]),
    ("conformance/book_table.py", ["BOOK TABLE GREEN",
                                   "books swept: 1,536",
                                   "MATCHES the stored table"]),
    ("conformance/passport_table.py", ["PASSPORT TABLE GREEN",
                                       "systems swept: 1,728",
                                       "0 violations"]),
    ("conformance/ztl_table.py", ["ZTL TABLE GREEN",
                                  "132 formulas x 9 markings = 1,188 verdicts",
                                  "VERDICT Z: 6 of 1,188"]),
    ("conformance/solver_table.py", ["SOLVER TABLE GREEN",
                                     "cases swept: 480",
                                     "case: 0 laundered values"]),
    ("db/probe_ledger.py", ["LEDGER PROBE GREEN",
                            "4: billed, line_a, line_b, margin",
                            "6500 EARNED  ->  6500 ON CREDIT"]),
    ("db/probe_assertions.py", ["ASSERTIONS PROBE GREEN",
                                "NEITHER 2   of 12",
                                "pairs that are INCOMPARABLE               55",
                                "grades that map to 'credit'               15"]),
    ("db/probe_lattice.py", ["LATTICE PROBE GREEN",
                             "coherent ways to draw the earned/credit line   168",
                             "is `billed` EARNED?   yes under 84 thresholds",
                             "margin     2  documentary"]),
    ("db/probe_override.py", ["OVERRIDE PROBE GREEN",
                              "13450 (and no idea what it added)",
                              "13450 ON CREDIT (2 of the parts)",
                              "thresholds where the two DISAGREE     118"]),
    ("db/probe_failures.py", ["FAILURES PROBE GREEN", "TOUCHES   2 of 8",
                              "OUT       4 of 8",
                              "Wirecard would have printed EARNED"]),
    ("db/probe_system_errors.py", ["SYSTEM ERRORS PROBE GREEN",
                                   "cannot compare 'lbf' with 'N'",
                                   "the formula as WRITTEN   -> EARNED",
                                   "-> ['dataset', 'finding', 'policy']",
                                   "CAUGHT 1 of 3   CAUGHT ONLY IF DECLARED 1"]),
    ("db/probe_sheet.py", ["SHEET PROBE GREEN",
                           "B6 <- B1, B2, B3, B4",
                           "(B2) turns out wrong  ->  margin, over_ceiling, "
                           "subtotal, vat, total",
                           "the count of links anybody typed is ZERO"]),
    ("db/probe_swarm.py", ["SWARM PROBE GREEN",
                           "one compromised agent, median fallout",
                           "Not a curve — a collapse"]),
    ("db/probe_topology.py", ["TOPOLOGY PROBE GREEN",
                              "random-local", "hierarchy", "scale-free",
                              "THE THRESHOLD IS AN ARTEFACT OF WHERE YOU AIM",
                              "<- deliberately targeted"]),
    ("db/probe_containment.py", ["CONTAINMENT PROBE GREEN",
                                 "THE COMMANDER    -> 100,000 of 100,000 fall",
                                 "the commander costs 100,000"]),
    ("db/probe_criterion.py", ["CRITERION PROBE GREEN",
                                 "The minimum does not determine C",
                                 # These two pin the CORRECTED claim. `1 - q* =
                                 # r* exactly` was pinned by a 1e-9 assert over
                                 # a 0.05 grid — it could not fail. The markers
                                 # now hold the gap the finer sweep shows, so
                                 # `exactly` cannot creep back.
                                 "ONE NUMBER OR TWO",
                                 "<- the gap the grid hid"]),
    ("db/probe_classes.py", ["CLASSES PROBE GREEN",
                             "two dimensions (evidence, authority)   r* = 0.65",
                             "four (plus shared model and sensor)    r* = 0.75",
                             "A_crit = 1.000, from authority root"]),
    ("db/probe_roots.py", ["ROOTS PROBE GREEN",
                           "1 authority root                   A_crit = 1.000",
                           "3 roots, SHARED upstream           A_crit = 1.000",
                           "THE SHARED UPSTREAM"]),
    ("db/probe_blindspot.py", ["BLINDSPOT PROBE GREEN",
                               "THE MAGNITUDE DID NOT REPRODUCE",
                               "THE DIRECTION HOLDS FOR THIS KIND OF EDGE",
                               "THE OTHER KIND OF MISSING EDGE"]),
    ("db/probe_currentness.py", ["CURRENTNESS PROBE GREEN",
                                 "A PREDICTION OF MINE, REFUTED BY ITS OWN TABLE",
                                 "blind steps == update lag, exactly",
                                 "max tolerable lag = action budget"]),
    ("db/probe_gate.py", ["A RUNTIME GATE",
                          "CONTAINS A FAILURE OF MY OWN",
                          "Purely descriptive, third pass",
                          "may continue to TREAT its current warrant as satisfying the"]),
    # The measured-against-the-package rows, so a future edit to the ledger's
    # claims cannot quietly drop what installing ProvSQL cost us.
    ("db/probe_provenance.py", ["PROVENANCE PROBE GREEN",
                                "inv-17 forged, what falls: line_a, line_b, "
                                "billed, margin",
                                "expected(sum(amount))` = 2000",
                                "cover more of this than expected"]),
    ("db/probe_sensitivity.py", ["SENSITIVITY PROBE GREEN",
                                 "BOTH REAL",
                                 "ANOTHER CONCLUSION WRITTEN BEFORE THE TABLE"]),
    # NO NUMERIC MARKERS. This stand reads the host's own package database,
    # so its figures differ per machine by design; pinning one machine's
    # A_crit made GitHub red for measuring correctly.
    ("db/probe_real.py", ["REAL PROBE GREEN",
                          "requirement groups offering an alternative",
                          "figures are this host's"]),
    ("db/probe_variance.py", ["VARIANCE PROBE GREEN",
                              "median 0.725", "varies 0.6..0.75",
                              "A_crit, 2 roots, either                median 0.117"]),
    # GREEN ON ONE INTERPRETER IS NOT A RESULT. Added 2026-08-18 after CI went
    # red on a file nobody had touched: an f-string with a line-spanning
    # replacement field, legal from 3.12 and a SyntaxError on the 3.11 the
    # workflow installs. The author's machine ran 3.12 and this runner said
    # ALL GREEN. Same shape as the cogito.py lesson, different costume.
    ("inventory/py_version_floor.py", ["PYTHON FLOOR"]),
    ("inventory/note_claims.py", ["NOTE CLAIMS GREEN",
                                  "37 + 10 claims and 25 figures"]),
    # Added 2026-08-17 after a pre-deposit review found the same defect four
    # times: a claim withdrawn in one place and left standing in another. The
    # figure scan cannot see it — the numbers were right and the sentences
    # were false. On its first run it found a fifth site, in a third document
    # neither review had opened.
    ("inventory/withdrawn_claims.py", ["WITHDRAWN CLAIMS GREEN",
                                       "none live"]),
    # The corpus's own prose through the corpus's own judge. Added after three
    # review rounds each found the same class and each fix produced a fresh
    # instance: a review reports what a reviewer noticed, this reports every
    # sentence entered, and what is NOT entered shows up as a gap in the count.
    ("inventory/prose_warrant.py", ["PROSE WARRANT GREEN",
                                    "4 corrections that pay them off"]),
    ("inventory/prose_batch.py", ["PROSE BATCH GREEN", "none drifted"]),
    # ВЖИВЛЕНО 2026-09-05. Всякое имя модуля и теоремы, названное в статье,
    # обязано существовать в корпусе. Ловит расхождение в ОБЕ стороны: ссылку
    # на несуществующее (завышение) и — через глаз читателя — модуль, о котором
    # статья молчит (занижение; в этот день таких нашлось семь разделов).
    # Умеет падать: испытан подложенными `ZNoSuch.lean` и опечаткой в имени,
    # поймал оба. Ядровые имена, которые статья называет как ИЗБЕГАЕМЫЕ,
    # проверяются у компилятора, а не по нашему списку.
    ("inventory/СВЕРКА-ССЫЛОК.py", ["СВЕРКА ССЫЛОК ЗЕЛЕНО", "расхождений 0"]),
    # ВЖИВЛЕНО 2026-09-05. Ярус надёжности четырёх правил γ/δ — ПРОМЕР перед
    # тем, как начинать порт §27. Три правила на пустом списке живут в
    # корпусе; четвёртое (F:∀ → N, ему нужно ¬∀→∃¬) сломало бы инвариант и
    # потому лежит ВНЕ корпуса, в probes/, и меряется этим стендом.
    # Падает в ОБЕ стороны, испытано: если четвёртое станет чистым — красно
    # (находка), если чистое загрязнится — красно.
    ("inventory/ПАРАМЕТР-ЯРУС.py", ["ЯРУС γ/δ ЗЕЛЕНО", "расхождений 0"]),
    # ПОРОГ-CI.py В НАБОР НЕ ВХОДИТ, И ЭТО ИСПРАВЛЕНИЕ, А НЕ УПУЩЕНИЕ.
    # Я вживил его 2026-09-05 и тут же получил КРАСНОЕ у paper_claims.py:
    # мой стенд гонит СВОЙ `lake build` параллельно с чужими — ровно та
    # гонка, которую шапка ci-sim.sh описывает дословно про этот самый файл.
    # И сторожил он то, что paper_claims уже сторожит («CI floor tracks the
    # corpus»). Два сторожа на одном предмете — не вдвое надёжнее, а
    # источник ложного красного. Прибор остался как ЧИНИЛКА:
    #     python3 inventory/ПОРОГ-CI.py --fix
    # Проверку держит paper_claims.py.
    ("inventory/paper_claims.py", ["PAPER CLAIMS GREEN"]),
    ("inventory/docket_claims.py", ["DOCKET TABLE GREEN",
                                    "rows printed in the paper: 21"]),
    ("inventory/corpus_book.py", ["CORPUS BOOK GREEN", "census: {'EARNED': 15}",
                                  "at 8 of 15 claims",
                                  "tomova                           [8, 8]",
                                  "the machine's own trust surface: 0 of 15",
                                  "grounds we cannot re-establish at all: ['tomova']",
                                  "the trust brackets, ground by ground: [(3, 3), (4, 4), (5, 5), (8, 8)]",
                                  "ASSUMED and unverifiable: the 6 external names below denote 6 distinct grounds",
                                  "if lake-build and tomova were one: 3 + 8 -> 10",
                                  "... 13 such pairs in all"]),
    ("pssl/E27_instrument.py", ["E27 GREEN", "7 blindnesses reproduced",
                                "blindnesses that silently changed the answer: 7 of 7"]),
    # The other solved dilemmas (2026-11-23): never wired here, so the pure branch left three of them asserting the
    # removed lazy register's Z for an ungrounded name and two importing fixedpoint.LAZY. Marker = the file's last line.
    ("dilemmas/solved/collective/collective.py", ["per person, down to ten."]),
    ("dilemmas/solved/conformity/conformity.py", ["own choice, and the chosen ground holds as a fixed point. Выбирай!"]),
    ("dilemmas/solved/foreknowledge/rambam.py", ["to take that credit."]),
    ("dilemmas/solved/job/job.py", ["itself grades affirmation-on-credit as the sin."]),
    ("dilemmas/solved/money/money.py", ["see THE RULING.)"]),
    ("dilemmas/solved/retribution/retribution.py", ["and the steer-out is the curator's corrected aphorism (see steer)."]),
    ("dilemmas/solved/truths/truths.py", ["difference between truth and lie is whether '=' has been paid for."]),
    ("dilemmas/solved/sorites/sorites.py", ["SORITES GREEN",
                             "'some grain is a cliff' (H & ~H-) = F",
                             "the same sum against a cited norm: EARNED"]),
    # The philosophical case stands. They were written 2026-08-08 and were
    # never wired here — measured 2026-08-13: all five still green, but for
    # three months they held by luck while the judge kept changing. The
    # markers below pin the FINDING of each file, not merely its exit code.
    ("dilemmas/plato_third_man.py", [
        "ok  regress engine, all links dirty                                     ON CREDIT T  until-verification weak=['g', 'n', 'r', 's']",
        "ok  middle Plato: every premise granted — regress still not delivered   OPEN      F  until-verification weak=['r']"]),
    ("dilemmas/agrippa.py", [
        "ok  F1 inference itself, everything dirty                      UNEARNED, CLASSICALLY TRUE T hereditary         weak=['j', 'k', 'ra', 'rb', 'rc']",
        "ok  F2 everything granted EXCEPT j                             OPEN      F until-verification weak=['j']"]),
    ("dilemmas/hume_guillotine.py", [
        "ok  F1 is -> ought, fact granted: nothing is delivered       OPEN      F until-verification weak=['o']",
        "ok  F2 bridge in place: bare modus ponens, classically true  UNEARNED, CLASSICALLY TRUE T hereditary         weak=['d', 'o']"]),
    ("dilemmas/trolley.py", [
        "ok  f -> o, the fact granted                                   OPEN              F until-verification weak=['o']",
        "TROLLEY: all measurements hold."]),
    ("dilemmas/cogito.py", [
        "ok  F1 t -> i, thinking granted: no delivery                 OPEN      F until-verification weak=['i']",
        "ok  F2 bridge in place: bare modus ponens, classically true  UNEARNED, CLASSICALLY TRUE T hereditary         weak=['i', 't']"]),
    ("dilemmas/many_worlds.py", [
        "MANY WORLDS: all measurements hold.",
        "ok  down-branch split into  5: Born P(up) = 1/3, branch counting P(up) = 1/6, total 1"]),
    ("dilemmas/firewall.py", [
        "FIREWALL: all measurements hold.",
        "ok  BR for the outside decoder: 1 earned future; BA for the infaller: 1 earned future"]),
    ("dilemmas/kochen_specker.py", [
        "KOCHEN–SPECKER: all measurements hold.",
        "ok  37 possible runs x 6 laws: refuted 0, earned 37, the rest open; in every run E1's conjunction false in every completion and E2's not"]),
    ("dilemmas/hardy.py", [
        "HARDY: all measurements hold.",
        "ok  13 possible runs x 3 laws: refuted 0, earned 17, the rest open"]),
    ("dilemmas/zero_power_zero.py", [
        "ZERO TO THE ZERO: all measurements hold."]),
    ("dilemmas/series.py", [
        "SERIES: all measurements hold."]),
    ("dilemmas/expectations.py", [
        "EXPECTATIONS: all measurements hold."]),
    ("dilemmas/galileo.py", [
        "GALILEO AND HILBERT: all measurements hold."]),
    ("dilemmas/point_nine.py", [
        "POINT NINE: all measurements hold."]),
    ("dilemmas/monty_hall.py", [
        "MONTY HALL: all measurements hold."]),
    ("dilemmas/simpson.py", [
        "SIMPSON: all measurements hold."]),
    ("dilemmas/banach_tarski.py", ["BANACH-TARSKI: all measurements hold",
                                   "INFEASIBLE — no invariant finitely additive probability",
                                   "CONSERVE (the pieces' volumes add up): E"]),
    ("dilemmas/skolem.py", ["SKOLEM: all measurements hold",
                            "is true in 12 (a bijection in stock) and false in 4"]),
    ("dilemmas/burali_forti.py", ["BURALI-FORTI: all measurements hold",
                                  "V_5: 65536 sets; its ordinals are 0..4; their collection is the ordinal 5 — in V_5: False",
                                  "PARADOX, the claim's credit UNREDEEMABLE"]),
    ("dilemmas/diophantine.py", ["DIOPHANTINE: all measurements hold",
                                 "root is x = 1,766,319,049, y = 226,153,980",
                                 "a naive 'searched, so no root' gives EARNED — and is wrong"]),
    ("dilemmas/zeno.py", [
        "ZENO AND THE HORN: all measurements hold."]),
    ("dilemmas/sleeping_beauty.py", [
        "SLEEPING BEAUTY: all measurements hold.",
        "   the unit unnamed (P a convention)             OPEN      OPEN      EARNED    EARNED    ['stipulate P']"]),
    ("dilemmas/perron.py", [
        "PERRON: all measurements hold.",
        "   Frege/Strawson (presupposes existence): E — the subject is absent, nothing to check"]),
    ("dilemmas/bertrand.py", [
        "BERTRAND: all measurements hold.",
        "   Jaynes's invariance stipulated                       EARNED     EARNED     REFUTED  ",
        "   P a convention (no measure named):       OPEN, cure ['stipulate P']"]),
    ("dilemmas/girard.py", [
        "N = 6: least fixed point all N; UNDERDETERMINED — 6 classical models; oscillation period 2; refusal until stipulation",
        "any composition: 267 random formulas whose guilt depends on the copied step — EARNED 0; ON CREDIT 69, OPEN 198",
        "all nine claims of the essay that a machine can check: the kernel says the same"]),
    ("dilemmas/wigner_friends.py", [
        "WIGNER'S FRIENDS: all measurements hold.",
        "ok  at F's own time, 'F-bar saw tails' from 'F saw up' and the rule: OPEN (an inference, not a witnessing)"]),
    ("dilemmas/bell.py", [
        "BELL: all measurements hold.",
        "ok  turning number of the eight = +0.000 (a circle: 1, a double cover: 2)",
        "ok  Bell's dilemma not(PI & OI & MI): ON CREDIT, ceiling frozen = True (earned futures 0/1)"]),
    ("dilemmas/indistinguishable.py", [
        "INDISTINGUISHABLE: all measurements hold.",
        "ok  n=3 k=2: labelled (on credit) 8, EARNED distinct 4, Bose-Einstein C(n+k-1,n) = 4"]),
    ("dilemmas/benacerraf.py", [
        "BENACERRAF DONE",
        "PREDICTION CHECK: 1 miss(es):",
        "   arithmetic/order facts checked: 187; disagreements between the encodings: 0",
        "   all four together: F UNEARNED, CLASSICALLY FALSE, checks ['A', 'E', 'S']"]),
    ("dilemmas/continuum.py", [
        "CONTINUUM DONE",
        "   lists 66066; the diagonal found in its own list 0 times",
        "   'CH', universe undeclared: F OPEN, checks ['u']",
        "   'ZFC decides neither' under the laws: T ON CREDIT, checks ['con', 'pc', 'pn']",
        "   realist 'CH in V': stamp Z_PERMANENT; ceiling frozen = True (earned futures 0/1)"]),
    ("dilemmas/lucas_penrose.py", [
        "LUCAS-PENROSE DONE",
        "PREDICTION CHECK: 0 miss(es)",
        "   Lucas's conclusion, kc dirty: T ON CREDIT; killing completions 3, kc in them: ['F']",
        "   kc: Z_PERMANENT; Lucas–Penrose package ceiling frozen = True (earned futures 0/1)"]),
    ("dilemmas/grue.py", [
        "GRUE DONE",
        "PREDICTION CHECK: 0 miss(es)",
        "   worlds consistent with the evidence 8; 'all green' holds in 1, 'all grue' in 1",
        "   clean markings: 0 disagreements over 24; colour dirty: 7 over 12",
        "   flip the date, sample fixed: green detector changes 0/2, grue detector 2/2"]),
    ("dilemmas/voting.py", [
        "VOTING DONE",
        "PREDICTION CHECK: 1 miss(es):",
        "   'the majority is right each time': UNEARNED, CLASSICALLY FALSE",
        "   the majority is right on all three, the law not laid: OPEN; the law laid and grounded: UNEARNED, CLASSICALLY FALSE",
        "   no answer, not needed today: EARNED; no answer, needed today: REFUTED; an answer on dirty facts: OPEN / OPEN",
        "   the three words keep one value: UNEARNED, CLASSICALLY FALSE; only two of them, one or none do: ['OPEN']; cleaned, all 8 ways: ['REFUTED']",
        "   three trusts and an order: UNEARNED, CLASSICALLY FALSE",
        "   k impossible sentences, at most r rejections each: possible iff k*r >= n; 0 exceptions in 81"]),
    ("dilemmas/wason.py", [
        "WASON DONE",
        "PREDICTION CHECK: 0 miss(es)",
        "   the four cards at once: OPEN; the rule holds in 4 of 16 ways the hidden sides may be",
        "odd ones: 0",
        "   [W4c] as predicted: with NOT, 15 of 24 still take A and 4"]),
    ("dilemmas/way_out.py", [
        "WAY OUT DONE",
        "PREDICTION CHECK: 0 miss(es)",
        "   [S2b] as predicted: called verified with no ground: accepted False, ['E_NOGROUND']",
        "   [S8c] as predicted: em not taken, as in VR"]),
    ("dilemmas/between.py", [
        "BETWEEN DONE",
        "PREDICTION CHECK: 0 miss(es)",
        "   [B2b] as predicted: the same, mazes answered by the excluded middle and choice",
        "   [B3b] as predicted: the same with the mazes answered"]),
    ("dilemmas/ceiling.py", [
        "CEILING DONE",
        "PREDICTION CHECK: 0 miss(es)",
        "   3000 random claims, all completions of each: settled T 948, F 623, open 1429; the judge differs in 0",
        "under L REFUTED, under Cohen's extension EARNED"]),
    ("dilemmas/finite_plan.py", [
        "FINITE PLAN DONE",
        "PREDICTION CHECK: 0 miss(es)",
        "   [P1] as predicted: the test, the room, the list, no room beside the list",
        "   [P3] as predicted: the free part together with the places"]),
    ("dilemmas/chance.py", [
        "CHANCE DONE",
        "PREDICTION CHECK: 2 miss(es)",
        "   from the full list: heads ON CREDIT, tails ON CREDIT, not heads ON CREDIT; said alone: heads OPEN, tails OPEN",
        "   our chip, 99%: two particles, at least 0.3396 of the rounds; three particles, at least 0.8290",
        "   every record has the same probability in both orders: 54 of 54 pairs of questions; signs of the lines: 54 of 54; equal answers on a common cell: 18 of 18",
        "   it writes the best envelopes, other digits ask: 7379 of 10000 won; it knows the questions beforehand: 10000 of 10000"]),
    ("dilemmas/theseus.py", [
        "ok  step 0: material T (ledger)       structural T (witness re-checked)",
        "ok  step 1: material F (culprit n0)   structural T (witness re-checked)"]),
    ("dilemmas/agrippa_critics.py", [
        "    over every base: act -> [True], posit -> [False, True]",
        "Albert, second move: who chose the base?                                 FAILS    —",
        "Albert, second move, against a POSIT (control)                           STANDS   —",
        "17 rows: 10 fail on a measured premise, 2 stand, 5 rest on credit."]),
    ("dilemmas/agrippa_nullary.py", ["AGRIPPA-NULLARY GREEN",
                        "UNDERDETERMINED  settings=2",
                        "GROUNDED         settings=1",
                        "withdraw the act      : REFUSED",
                        "declared_structural: ['performed/my-favourite-axiom']"]),
    ("dilemmas/agrippa_book.py", ["AGRIPPA-BOOK GREEN",
                        "the last resting on nothing: {'ON CREDIT': 5}",
                        "blast radius of that one document: 5 of 5",
                        "retract doc5b   -> [5, 5] of 5",
                        "blast radius of each document: [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]",
                        "take BOTH grounds under the bottom claim: ['v5'] moves",
                        "the strict reading of the web IS the tower",
                        "retract the original: nothing falls"]),
    ("dilemmas/epoch_line.py", ["EPOCH-LINE GREEN",
                        "the assertion, over all 9 markings: ['REFUTED', 'UNEARNED, CLASSICALLY FALSE']",
                        "with earned costs FROZEN — no expire allowed: 1 distinct answers, [100]",
                        "moore            single-marking",
                        "surprise exam    verify-only",
                        "berry            needs-expire"]),
    # THE AVENGER, 2026-08-18. The curator asked whether Tarski's
    # infinite regress reaches ZTL, whose bullet is in quarantine. The
    # revenge sentence is buildable — `isZ` is expressible inside, and
    # `lean/ZTL.lean` calls that "the avenger's door" — and it lands in
    # a category that already existed. Pinned so the classification
    # cannot drift silently.
    ("dilemmas/avenger.py", ["AVENGER STAND GREEN"]),
    # 2026-11-09, the curator: "парадоксы какие нибудь новые" — three a scout picked outside the corpus
    ("dilemmas/knower.py", ["KNOWER GREEN", "designated markings: 0 of 9",
                            "d=Z kd=Z: UNEARNED, CLASSICALLY TRUE"]),
    ("dilemmas/newcomb.py", ["NEWCOMB GREEN", "zero at p* = 1001/2000", "ev = Z: OPEN, the check named: ['ev']"]),
    ("dilemmas/raven.py", ["RAVEN GREEN", "r=T b=Z:  raven->black OPEN        non-black->non-raven ON CREDIT"]),
    ("dilemmas/moore.py", ["MOORE GREEN",
                           "'it is raining but I do not believe it'  : 1 of 9",
                           "'raining, and I do not believe it', asserted: 0 of 9",
                           "omissive, over all 9 markings   : ['REFUTED', 'UNEARNED, CLASSICALLY FALSE']",
                           "the surviving marking(s): [{'p': 'T', 'bp': 'T', 'bt': 'F'}]"]),
    ("dilemmas/lottery.py", ["LOTTERY GREEN", "the lower end IS the lottery",
                             "5 losses believed: 'some ticket wins' -> REFUTED",
                             "credit & credit : OPEN"]),
    ("dilemmas/berry.py", ["BERRY GREEN",
                           "100 -> 107 -> 170 -> 177",
                           "E — no number left unnamed"]),
    ("dilemmas/omnipotence.py", ["OMNIPOTENCE GREEN",
                                 "'a stone heavier than an unlimited capacity': REFUTED",
                                 "liftable_by_him             : PARADOX",
                                 "'a capacity both unlimited and exceeded': E"]),
    ("dilemmas/ought_can.py", ["OUGHT_CAN GREEN",
                               "'filed by the 10th?': OPEN",
                               "a compliant date exists for each half alone: True and True",
                               "'save both, with means for one': REFUTED"]),
    ("dilemmas/lifeline.py", ["LIFELINE GREEN",
                              "All three are consistent",
                              "who is it, checkable = False",
                              "'one bearer persists'       : OPEN",
                              "CONTEST TYPE",
                              "'I am alive' (a claim about now)        : until-verification"]),
    ("dilemmas/closure.py", ["CLOSURE GREEN",
                             "FAILS, counterexample",
                             "acts that settle it -> NONE",
                             "vat stipulated away: hands EARNED"]),
    # Поставлен 2026-09-19 под пост №7 («параметр, который не твой»).
    # Сторожим ОБА чтения: при ОДНОМ чужом параметре держатся 14 законов,
    # при ЛЮБОМ чужом — 12. Первое чуть не ушло в пост как второе: та же
    # подмена узкого счёта широким, что была с 1263 против 1840.
    ("dilemmas/dirty_param.py", ["DIRTY-PARAM GREEN",
                        "14 usable, 12 refuted", "12 usable, 14 refuted",
                        "laws that hold if X is merely UNKNOWN but fixed: 26",
                        "X ∨ ¬X with X from System 2:  F"]),
    ("dilemmas/surprise.py", ["SURPRISE GREEN",
                              "days left for a surprise: 0",
                              "days left for a surprise: 5",
                              "WARRANTY BELONGS TO A LEDGER"]),
    ("dilemmas/collatz.py", ["COLLATZ GREEN",
                             "changes of verdict or grade as the checked part grows: 0",
                             "the two F's are not the same F"]),
    ("dilemmas/tautology_boundary.py", ["BOUNDARY GREEN",
                                        "TAUTOLOGY HELD",
                                        "pipeline is LIVE"]),
    ("dilemmas/quantum_ladder.py",
                       ["0 of 512",
                        "0 of 64",
                        "Sasaki MP a∧(a→s b) ≤ b: True (216/216 triples)",
                        "iron at every rung"]),
    # The judge decides inside a declared world; the studio only displays it.
    ("zboundary.py", ["ZBOUNDARY GREEN"]),
    ("zclassify.py",   ["genres present among the classified cases: ['loop']",
                        "docket complete — every row pinned",
                        "Kripke transported, total",
                        "barber = Grelling = R∈R = liar",
                        "⊥ := s∧¬s is F for every s ⇒ the same PARADOX"]),
]


def _run_one(item):
    script, markers = item
    # ZTL_SUITE tells a stand it is running inside the suite rather than by
    # hand. Only one stand reads it so far — conformance/judge_table.py,
    # which spreads its sweep over every core standalone and takes a single
    # process here, because the suite already saturates the machine and the
    # sweep is well off its critical path. A stand that forks 32 workers
    # inside a 30-way pool fights the run it belongs to.
    r = subprocess.run([sys.executable, script], env=dict(os.environ,
                       ZTL_SUITE="1"),
                       capture_output=True, text=True, timeout=900)
    # A stand may SKIP when an optional third-party backend is absent (the
    # quantum probes need qiskit-aer). A skip is NOT a pass: it is reported
    # separately, its markers are not claimed, and the summary says how many
    # stands actually ran. It is also not a failure — an unavailable device
    # is not a refuted theorem.
    # ONE EXIT, deliberately. This function used to return early on the skip
    # path, and when `why` was added to the normal path the two shapes
    # diverged — 4 values against 5. The suite then died with
    # `ValueError: not enough values to unpack` the moment a stand actually
    # skipped, which never happens on the author's machine (qiskit-aer is
    # installed here) and always happens on CI, where it is not. The change
    # that made CI failures legible was the change that broke CI. A single
    # exit makes that particular divergence unrepresentable.
    out_dir = os.environ.get("ZTL_SUITE_OUT")
    if out_dir:                                 # this run's output cache (see AFTER_POOL below)
        with open(os.path.join(out_dir, script.replace("/", "__") + ".out"), "w", encoding="utf-8") as fh:
            fh.write(r.stdout + r.stderr)
    missing, why = [], ""
    if r.returncode == 0 and "SKIPPED" in r.stdout:
        # A skip is NOT a pass: it is reported separately, its markers are not
        # claimed, and the summary says how many stands actually ran. It is
        # also not a failure — an unavailable device is not a refuted theorem.
        ok = "skip"
    else:
        missing = [m for m in markers if m not in r.stdout]
        ok = r.returncode == 0 and not missing
        # WHY, not only WHAT. Three times a stand went red on CI while passing
        # here, and the report said which markers were absent and nothing
        # about the cause — so the author guessed, twice wrongly, at a machine
        # he cannot open. When a stand fails, its last stderr line goes with
        # the verdict: an exception type and message is usually the whole
        # diagnosis, and it costs nothing to carry.
        if not ok:
            tail = [ln for ln in (r.stderr or "").strip().splitlines()
                    if ln.strip()]
            if tail:
                why = tail[-1][:200]
            elif not r.stdout.strip():
                why = "no output at all"
    return script, ok, missing, r.returncode, why


# STANDS THAT READ OTHER STANDS' OUTPUT run AFTER the pool, from this run's cache (2026-10-04, curator: "run_all
# is slow — what brakes it?"). inventory/note_claims.py re-ran all twenty db/probe_* programs and zbook.py to
# read their figures — programs the pool had just run as stands — and was one of the two long poles (~350 s).
# Now the pool writes every stand's stdout+stderr to a per-run directory (ZTL_SUITE_OUT) and note_claims reads
# it; a program missing from the cache (an --only run) is still run by note_claims itself. Same programs, same
# run, same outputs — the comparison is now against EXACTLY the outputs the suite judged.
AFTER_POOL = ("inventory/note_claims.py",)


def _selftest_runner():
    """The runner runs the stands; nothing ran the runner.

    `_run_one` has three outcomes — pass, fail, skip — and the SKIP branch is
    dead code on the author's machine, where every optional backend is
    installed. It was therefore the branch that broke: it kept returning a
    4-tuple after the other two grew a fifth field, and the suite died on CI
    with `ValueError: not enough values to unpack` in the middle of a run.
    Green here, red there, and the cause invisible from here.

    So the branch that cannot fire locally is fired deliberately, on two
    throwaway scripts, before the real run. It costs a fraction of a second
    and it is the only part of this file that tests this file.
    """
    import tempfile
    cases = [("print('SKIPPED — no backend')", "skip"),
             ("import sys; sys.exit('boom')", False),
             ("print('MARKER HERE')", True)]
    d = tempfile.mkdtemp()
    for i, (src, want) in enumerate(cases):
        p = os.path.join(d, f"case{i}.py")
        with open(p, "w", encoding="utf-8") as fh:
            fh.write(src + "\n")
        got = _run_one((p, ["MARKER HERE"]))
        assert len(got) == 5, (
            f"_run_one returned {len(got)} values for the "
            f"{'skip' if want == 'skip' else want} case, not 5 — the bug that "
            f"crashed CI on 2026-08-17")
        _script, ok, _missing, _rc, _why = got
        assert ok == want, f"expected {want!r} for case{i}, got {ok!r}"
        os.unlink(p)
    os.rmdir(d)


def main():
    """Flags, because a full pass costs about two minutes and most edits
    touch one stand: `--only <substring>` runs the matching stands (and
    skips Lean unless a Lean file is what changed), `--no-lean` drops the
    `lake build`. No flag = everything, which is what a commit deserves."""
    _selftest_runner()
    argv = sys.argv[1:]
    pattern = None
    if "--only" in argv:
        pattern = argv[argv.index("--only") + 1]
    skip_lean = "--no-lean" in argv or pattern is not None
    if pattern:
        # `a|b` selects either, because the stands one wants to re-check after
        # a change are rarely a common substring.
        pats = pattern.split("|")
        globals()["STANDS"] = [(s_, m) for s_, m in STANDS
                               if any(p in s_ for p in pats)]
        if not STANDS:
            print(f"no stand matches {pattern!r}")
            return 1
    # A LISTED STAND MUST BE IN THE REPOSITORY. Learned 2026-08-13 from a
    # red CI run nobody could reproduce: `dilemmas/cogito.py` was wired into
    # this list after checking that it RAN, which it did — from the author's
    # working tree, where it had sat untracked for months. On a clean
    # checkout the file simply is not there, so the runner was green here and
    # red on GitHub, which is precisely the assurance this project refuses to
    # grant itself. Green on one machine is not a result; this check makes
    # the runner say so.
    import subprocess as _sp
    # -c core.quotePath=false — иначе git ЭКРАНИРУЕТ не-ASCII имена
    # ("\320\241\320\242…") и сторож не видит кириллических стендов:
    # 2026-08-31 он объявил СТАРШИНСТВО.py отсутствующим, хотя файл
    # отслеживается. Сторож, слепой к половине имён корпуса, выдаёт ЛОЖНЫЙ
    # красный так же легко, как ложный зелёный.
    _tracked = set(_sp.run(["git", "-c", "core.quotePath=false", "ls-files"],
                           capture_output=True,
                           text=True).stdout.split())
    if _tracked:                      # empty when run outside a git checkout
        _absent = [s for s, _m in STANDS if s not in _tracked]
        if _absent:
            print(f"RED: stands listed but not in the repository: {_absent}")
            print("     They may run here and cannot run anywhere else.")
            return 1

    failures = []
    # Stands are independent processes; run them on a pool. Kept
    # deterministic in REPORTING order (STANDS order), not completion
    # order, so the output reads the same as the sequential runner.
    from concurrent.futures import ThreadPoolExecutor, as_completed
    # Parallelism is bounded by the MACHINE, not by a constant. A fixed 30
    # is fine on a 32-core workstation and starves a 2-4 core CI runner: the
    # heaviest stand (pssl/ztl_signature.py, ~52 s alone) then exceeded the
    # old 300 s limit and the workflow died on a timeout, not on a result.
    # Green on the author's machine is exactly the assurance this project
    # refuses to grant itself, so the runner sets the width.
    # ZTL_JOBS caps the pool (2026-12-13: under a lease the suite gets ~3 GB; 30 stands at a time took more and the
    # cap stopped the run at stand 38 - MEASURED). Default unchanged.
    workers = max(2, min(int(os.environ.get("ZTL_JOBS", "30")), os.cpu_count() or 4, len(STANDS)))
    # Warm the Lean build ONCE before the pool. Several stands shell out to
    # `lake build` themselves (bridge.py compares 141 answers against the
    # kernel; inventory/paper_claims.py counts the #print axioms lines), and
    # on a COLD cache two of them racing over the same build directory come
    # back red. Locally the cache is always warm, so this was invisible here
    # and fatal in CI — found 2026-08-11 by running the suite in a fresh
    # clone, which is the only honest imitation of what CI sees.
    if not skip_lean:
        print("  warming the Lean build (cold cache would race the stands)…")
        subprocess.run(["lake", "build"], cwd="lean",
                       capture_output=True, text=True, timeout=1800)
    total = len(STANDS)
    results = {}
    # Live progress: the stands run in parallel and would otherwise print
    # nothing until all finish — which reads as "hung". Show a counter that
    # advances as each completes (reporting below stays in STANDS order).
    print(f"  running {total} stands, {workers} at a time — the slow part; progress below:",
          flush=True)
    import tempfile
    os.environ["ZTL_SUITE_OUT"] = tempfile.mkdtemp(prefix="ztl_suite_out_")
    first = [item for item in STANDS if item[0] not in AFTER_POOL]
    after = [item for item in STANDS if item[0] in AFTER_POOL]
    done = 0
    # TIMES (the curator, 2026-11-09: "так долго идут прогоны — реже или ускорить?"): each stand's wall time,
    # the slowest printed at the end — the long pole is measured, not guessed
    import time as _time
    times = {}
    t_pool = _time.time()

    def _timed(item):
        t0 = _time.time()
        r = _run_one(item)
        times[item[0]] = _time.time() - t0
        return r
    with ThreadPoolExecutor(max_workers=workers) as pool:
        futures = [pool.submit(_timed, item) for item in first]
        for fut in as_completed(futures):
            script, ok, missing, rc, why = fut.result()
            results[script] = (ok, missing, rc, why)
            done += 1
            print(f"\r    {done}/{total} stands finished…", end="", flush=True)
    t_pool = _time.time() - t_pool
    t_after = _time.time()
    for item in after:                          # they read the cache the pool just wrote
        script, ok, missing, rc, why = _timed(item)
        results[script] = (ok, missing, rc, why)
        done += 1
        print(f"\r    {done}/{total} stands finished…", end="", flush=True)
    print()
    t_after = _time.time() - t_after
    slow = sorted(times.items(), key=lambda kv: -kv[1])[:10]
    print(f"  times: the pool {t_pool:.0f} s ({len(first)} stands, {workers} at a time), after it {t_after:.0f} s "
          f"({len(after)}); the slowest: " + ", ".join(f"{k} {v:.0f} s" for k, v in slow))
    import shutil
    shutil.rmtree(os.environ.pop("ZTL_SUITE_OUT"), ignore_errors=True)
    skipped = []
    for script, _markers in STANDS:
        ok, missing, rc, why = results[script]
        status = "SKIP" if ok == "skip" else ("OK " if ok else "FAIL")
        print(f"  [{status}] {script}"
              + ("  — optional backend absent; nothing claimed"
                 if ok == "skip" else "")
              + (f"  — missing markers: {missing}" if missing else "")
              + (f"  — exit code {rc}" if rc else "")
              + (f"\n           why: {why}" if why else ""))
        if ok == "skip":
            skipped.append(script)
        elif not ok:
            # THE SUMMARY CARRIES THE DIAGNOSIS, not just the name. Three
            # times on 2026-08-16 a red CI was reported by pasting the tail
            # of the log, which held `RED: ['db/probe_ledger.py']` and
            # nothing else — the missing marker was hundreds of lines above,
            # in stand order. A summary that says WHICH stand failed and not
            # WHY sends the reader back up a log they have already scrolled
            # past, and on somebody else's machine there may be no log left
            # to scroll. The failure line must be self-sufficient.
            reason = why or (f"missing {missing}" if missing
                             else f"exit code {rc}" if rc else "unknown")
            failures.append(f"{script} ({reason})")

    if skip_lean:
        print("  [skip] lean (not asked for — nothing claimed for it here)")
    else:
        print(f"  [....] lean: lake build ...  ({workers} stands ran in parallel)")
        t_lean = _time.time()
        r = subprocess.run(["lake", "build"], cwd="lean",
                           capture_output=True, text=True, timeout=900)
        # A SUBSTRING CHECK THAT CANNOT FAIL IS NOT A CHECK. This used to be
        # `"does not depend on any axioms" in output` — with 428 theorems
        # printing that line, it is true even when others print [propext].
        # The real audit is per-object and already exists; it simply was not
        # wired in here, only into CI. Found 2026-08-17 while registering a
        # new module.
        out = r.stdout + r.stderr
        leaked = [ln for ln in out.splitlines()
                  if "depends on axioms" in ln]
        audit = subprocess.run([sys.executable, "inventory/axiom_audit.py"],
                               capture_output=True, text=True, timeout=900)
        lean_ok = (r.returncode == 0 and not leaked
                   and audit.returncode == 0
                   and "ALL CLEAN" in audit.stdout)
        if leaked:
            print(f"  [FAIL] lean: {len(leaked)} object(s) carry axioms, "
                  f"first: {leaked[0].strip()[:90]}")
        print(f"  [{'OK ' if lean_ok else 'FAIL'}] lean (zero axioms: "
              f"{'confirmed' if lean_ok else 'NOT CONFIRMED'}; build + audit {_time.time() - t_lean:.0f} s)")
        if not lean_ok:
            failures.append("lean")

    print()
    if failures:
        print(f"RED: {failures}")
        return 1
    # Say what was actually exercised. "ALL GREEN: 59" while two stands never
    # ran would be exactly the kind of assurance this project refuses itself.
    ran = len(STANDS) - len(skipped)
    if skipped:
        print(f"ALL GREEN: {ran} of {len(STANDS)} stands + Lean "
              f"({len(skipped)} SKIPPED, backend absent: "
              f"{', '.join(skipped)} — nothing claimed for them).")
    else:
        print(f"ALL GREEN: {len(STANDS)} stands"
              + ("" if skip_lean else " + Lean")
              + ("" if not skip_lean else " (Lean not run)") + ".")
    return 0


if __name__ == "__main__":
    sys.exit(main())
