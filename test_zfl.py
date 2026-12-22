# -*- coding: utf-8 -*-
"""
ZFL v2 end to end, with no browser in the way.

The studio is the point of this work, but a language that can only be
exercised through a web page is a language nobody can test. Everything the
form will do — validate a cell, assemble the sheet, decide which
instruments apply, run them — happens here first, headless and under
assert, so the UI can be a view over something already known to work rather
than the only place it works at all.

Run:  python3 tool/test_zfl.py
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import zfl                                                      # noqa: E402

MIXED = {
    "rows": [
        {"name": "line", "means": "the invoice line", "status": "verified",
         "ground": "inv-17", "value": "1500", "unit": "RUB"},
        {"name": "budget", "means": "the ceiling", "status": "verified",
         "ground": "order-4", "value": "5000", "unit": "RUB"},
        {"name": "rain", "means": "it is raining", "status": "unverified"},
        {"name": "L", "means": "this sentence is false", "status": "defined",
         "ground": "~Tr(L)"},
    ],
    "claim": "line <= budget",
}


# THE TRANSLATOR LIVES ONLY IN THE STUDIO TREE (2026-12-02: one test file for both trees). It calls language models,
# which the ZTL repository does not carry; where it is absent its two sections say so and stop — said, not silent.
# The word is NOT RUN, not SKIPPED: run_all reads SKIPPED anywhere in the output as the whole stand skipped.
import importlib.util as _ilu
_HAS_TRANSLATOR = _ilu.find_spec("translator") is not None and _ilu.find_spec("providers") is not None


def _no_translator(name):
    if _HAS_TRANSLATOR:
        return False
    print(f"   NOT RUN in this tree: {name} needs the studio's translator (it lives only in ztlstudio)")
    return True


def sec1_one_table_three_instruments():
    print("-" * 72)
    print("1. ONE TABLE, AND NOBODY DECLARED A GENRE")
    r = zfl.run(MIXED)
    assert r["ok"], r["issues"]
    print(f"   applies: {r['applies']}")
    assert r["applies"] == {"numeric": True, "passport": True,
                            "ledger": True, "epoch": False, "judge": True,
                            "degree": False, "bounds": False}
    rep = r["report"]
    print(f"   assembled sheet    : {rep['numeric']['sheet']}")
    print(f"   the invoice claim  : {rep['numeric']['disposition']}")
    print(f"   the liar row       : {rep['passport'][0]['kind']} "
          f"({rep['passport'][0]['detail'][:38]}…)")
    assert rep["numeric"]["disposition"] == "EARNED"
    assert rep["passport"][0]["kind"] == "PARADOX"
    print("   Four rows in one table, and two instruments answered without")
    print("   being chosen: the numeric floor compared roubles to roubles,")
    print("   the passport office convicted the liar. In v1 these were two")
    print("   genres, two tabs, and a declaration the writer had to get")
    print("   right before writing anything.")


def sec2_the_cells_are_checked_where_the_eye_is():
    print("-" * 72)
    print("2. ERRORS ADDRESSED TO A CELL, NOT TO A JSON PATH")
    bad = {"rows": [
        {"name": "a", "status": "verified"},
        {"name": "a", "status": "nonsense"},
        {"name": "L", "status": "defined", "ground": "~Tr(nowhere)"},
    ], "claim": "a <= budget"}
    issues = zfl.validate(bad)
    for i in issues:
        if i["level"] == "error":
            print(f"   {i['code']:16} {i['where']:18} {i['hint'][:44]}")
    codes = {i["code"] for i in issues}
    assert {"E_NOGROUND", "E_DUPNAME", "E_STATUS", "E_UNKNOWN_NAME"} <= codes
    print("   A verified name with nothing backing it, a duplicate, a status")
    print("   outside the four, a formula naming a row that does not exist —")
    print("   each answered at the cell the person is looking at. The typo")
    print("   in a name matters most: it is the commonest way to ask a")
    print("   perfectly well-formed question about nothing at all.")


def sec3_the_ledger_appears_when_it_is_wanted():
    print("-" * 72)
    print("3. TODAY'S LEDGER, REACHED FROM THE SAME TABLE")
    doc = {"rows": [
        {"name": "fee", "means": "the fee", "status": "verified",
         "ground": "cert-7", "ground_kind": "certificate", "value": "100"},
        {"name": "base", "means": "the base", "status": "verified",
         "ground": "deed", "value": "80"},
    ], "claim": "base <= fee"}
    r = zfl.run(doc)
    assert r["ok"], r["issues"]
    led = r["report"]["ledger"]
    print(f"   applies: {r['applies']}")
    for cid, v in led["claims"].items():
        print(f"   {cid:6} {v['disposition']:8} {v['assurance']}")
    print(f"   brackets: {led['brackets']}")
    print(f"   {led['naming']['assumption']}")
    assert r["applies"]["ledger"]
    assert led["claims"]["fee"]["assurance"]["under_expiry"] == "exposed"
    assert led["claims"]["base"]["assurance"]["under_expiry"] == "plain"
    print("   One dropdown — 'kind of ground: certificate' — and the whole")
    print("   of this morning's work arrives: the assurance frame, the trust")
    print("   brackets, the naming assumption printed beside them. The user")
    print("   never learns a syntax for any of it.")


def sec3b_what_the_ground_column_is_actually_for():
    print("-" * 72)
    print("3b. WHY THE GROUND NAME IS NOT DECORATION")
    apart = {"rows": [
        {"name": "a", "means": "first line", "status": "verified",
         "ground": "inv-17", "value": "100"},
        {"name": "b", "means": "second line", "status": "verified",
         "ground": "inv-18", "value": "200"}]}
    same = {"rows": [dict(apart["rows"][0]),
                     dict(apart["rows"][1], ground="inv-17")]}
    ia = zfl.run(apart)["report"]["ledger"]["brackets"]
    isame = zfl.run(same)["report"]["ledger"]["brackets"]
    print(f"   two lines on two documents : {ia}")
    print(f"   two lines on ONE document  : {isame}")
    assert ia == {"inv-17": [1, 1], "inv-18": [1, 1]}
    assert isame == {"inv-17": [2, 2]}
    print("   That is the whole answer to 'the ground column says nothing'.")
    print("   The name is opaque — the machine never looks inside it — but")
    print("   its IDENTITY is load-bearing: put two lines on one invoice and")
    print("   losing it costs two claims instead of one. Nothing else in the")
    print("   table can say that, and `means` certainly cannot: a gloss is")
    print("   for the reader, a ground is what the arithmetic of collapse")
    print("   runs on.")


def sec4_an_unknown_is_a_question_not_a_gap():
    print("-" * 72)
    print("4. ASKING FOR A NUMBER, WHICH IS WHAT PEOPLE ACTUALLY WANT")
    for claim in ("x - 10 = 20", "x - 10 == 20", "sum(x,x) = 60",
                  "-x + 100 = 70"):
        doc = {"rows": [{"name": "x", "means": "the unknown",
                         "status": "unverified", "value": "?"}],
               "claim": claim}
        r = zfl.run(doc)
        assert r["ok"], r["issues"]
        n = r["report"]["numeric"]
        sv = n["solved"]["x"]
        print(f"   {claim:16} -> {n['disposition']:8} x = {sv['lo']}"
              f"  ({sv['prov']})")
        assert n["disposition"] == "EARNED" and sv["lo"] == "30"
        # the last one carries a UNARY minus, which the arithmetic reader
        # could not parse until the curator asked it to solve an equation
        # that opened with one
        assert sv["pinned"] and sv["prov"] == "earned"
    print("   `x=?` in the table is a QUESTION, not a missing cell, so the")
    print("   solver answers it — and answers with the provenance the value")
    print("   inherited from the derivation. Judging alone would have said")
    print("   'measure x', which is true and useless when the sheet already")
    print("   determines it.")
    print("   And a lone `=` is read as equality wherever the document has")
    print("   quantities. `x - 10 = 20` is what a person writes; making them")
    print("   type `==` would be the machine's convenience charged to them.")



def sec4c_a_number_without_a_value_goes_back_to_the_translator():
    if _no_translator("sec4c_a_number_without_a_value_goes_back_to_the_translator"):
        return
    print("-" * 72)
    print("4c. A NAME READ AS A NUMBER NEEDS A VALUE — AND THE REPAIR LOOP HEARS IT")
    # MEASURED 2026-09-24 on the live studio: three questions in prose, the
    # formula translated right every time, the sought x left without a value
    # every time. The validator said nothing, so the repair loop never ran,
    # and the run answered "stray character '*'".
    import json
    import translator
    bad = {"rows": [{"name": "x", "means": "the number sought",
                     "status": "unverified"}],
           "claim": "x*x - 2*x + 5 == 0"}
    got = [(i["code"], i["where"]) for i in zfl.validate(bad)
           if i["level"] == "error"]
    assert got == [("E_NO_VALUE", "row 1 / value")], got
    r = zfl.run(bad)
    assert not r["ok"] and {i["code"] for i in r["issues"]
                            if i["level"] == "error"} == {"E_NO_VALUE"}, r
    fixed = json.loads(json.dumps(bad))
    fixed["rows"][0]["value"] = "?"
    heard, replies = [], [json.dumps(bad), json.dumps(fixed)]

    def model(messages, cfg, temperature=0.2):
        heard.append(messages[-1]["content"])
        return replies[min(len(heard), len(replies)) - 1]      # repeats its last word

    real, translator.llm = translator.llm, model
    try:
        out = translator.fill([{"role": "user", "content":
                                "Is there a number x such that x squared "
                                "minus 2x plus 5 equals zero?"}], "en")
    finally:
        translator.llm = real
    assert len(heard) == 2, heard
    assert "E_NO_VALUE" in heard[1] and "row 1 / value" in heard[1], heard[1]
    assert out["ok"] and out["repaired"], out
    assert out["doc"]["rows"][0]["value"] == "?", out["doc"]
    r = zfl.run(out["doc"])
    assert r["ok"] and r["report"]["numeric"]["disposition"], r
    # A VALID document the run refuses (the same day's live model): the loop
    # must hear the run too, and hear it in words, not as a Python error.
    odd = {"rows": [dict(fixed["rows"][0]),
                    {"name": "eq0", "means": "the equation holds", "status": "unverified"}],
           "claim": "eq0 == (x*x - 2*x + 5 == 0)"}
    assert zfl.validate(odd) == [] or not any(
        i["level"] == "error" for i in zfl.validate(odd)), zfl.validate(odd)
    heard2, replies2 = [], [json.dumps(odd), json.dumps(fixed)]

    def model2(messages, cfg, temperature=0.2):
        heard2.append(messages[-1]["content"])
        return replies2[min(len(heard2), len(replies2)) - 1]      # repeats its last word

    real, translator.llm = translator.llm, model2
    try:
        out2 = translator.fill([{"role": "user", "content": "Is there such an x?"}], "en")
    finally:
        translator.llm = real
    assert len(heard2) == 2 and "E_UNREADABLE" in heard2[1], heard2
    assert "not arithmetic" in heard2[1] and "NoneType" not in heard2[1], heard2[1]
    assert out2["ok"] and out2["repaired"] and zfl.run(out2["doc"])["ok"], out2
    # a POWER written as `^` (XOR): a number where a statement goes goes back
    power = json.loads(json.dumps(fixed))
    power["claim"] = "x^2 - 2*x + 5 == 0"
    got = [(i["code"], i["where"]) for i in zfl.validate(power) if i["level"] == "error"]
    assert got == [("E_NUMBER_AS_STATEMENT", "claim")], got
    heard4, replies4 = [], [json.dumps(power), json.dumps(fixed)]

    def model4(messages, cfg, temperature=0.2):
        heard4.append(messages[-1]["content"])
        return replies4[min(len(heard4), len(replies4)) - 1]      # repeats its last word

    real, translator.llm = translator.llm, model4
    try:
        out4 = translator.fill([{"role": "user", "content": "Is there such an x?"}], "en")
    finally:
        translator.llm = real
    assert len(heard4) == 2 and "E_NUMBER_AS_STATEMENT" in heard4[1] and "x*x" in heard4[1], heard4
    assert out4["ok"] and out4["repaired"] and out4["doc"]["claim"] == fixed["claim"], out4
    # and a document the run reads goes the mirror's way, not the repair's
    heard3, replies3 = [], [json.dumps(fixed), json.dumps(fixed)]

    def model3(messages, cfg, temperature=0.2):
        heard3.append(messages[-1]["content"])
        return replies3[min(len(heard3), len(replies3)) - 1]      # repeats its last word

    real, translator.llm = translator.llm, model3
    try:
        out3 = translator.fill([{"role": "user", "content": "Is there such an x?"}], "en")
    finally:
        translator.llm = real
    assert out3["ok"] and out3.get("mirrored") and not out3["repaired"], out3
    print("   x*x - 2*x + 5 == 0 with x left empty -> E_NO_VALUE at row 1 / value")
    print("   the repair turn carried it to the model; the returned x = ?,")
    print(f"   and the numeric floor answered: {r['report']['numeric']['disposition']}.")
    print("   The rule the translator was already told (a sought number gets ?)")
    print("   is now also what the validator enforces, so a model that forgets")
    print("   it is corrected by the loop instead of by the person.")
    print("   A document the validator passes and the run refuses (propositions")
    print("   compared with ==) goes back too, with the refusal in words; one the")
    print("   run reads still takes the mirror's path.")


def sec4d_a_name_that_multiplies_itself_is_one_number():
    print("-" * 72)
    print("4d. THE CURATOR'S X*X-2X+5=0: REFUTED, AND TWO ROOTS ARE TWO ANSWERS")
    q = {"name": "x", "means": "the number sought", "status": "unverified", "value": "?"}
    r = zfl.run({"rows": [q], "claim": "x*x - 2*x + 5 = 0"})
    n = r["report"]["numeric"]
    assert n["disposition"] == "REFUTED" and not n.get("missing"), n
    n = zfl.run({"rows": [q], "claim": "x*x - 5*x + 6 = 0"})["report"]["numeric"]
    assert n["disposition"] == "EARNED" and n["solved"]["x"]["roots"] == ["2", "3"], n
    n = zfl.run({"rows": [q], "claim": "x*x == 2"})["report"]["numeric"]
    assert n["disposition"] == "EARNED" and n["solved"]["x"]["roots"] == ["-√2", "√2"], n
    assert not any("still a box" in c for c in n["next_check"]), n["next_check"]
    m = {"name": "X", "means": "a measured number", "status": "verified",
         "ground": "doc-1", "value": "[-inf,inf]"}
    n = zfl.run({"rows": [m], "claim": "(X-1)*(X-1) + 4 == 0"})["report"]["numeric"]
    assert n["disposition"] == "REFUTED", n
    print("   x = ?: x*x - 2*x + 5 = 0 -> REFUTED (D = -16), and no 'needs a fact'")
    print("   x*x - 5*x + 6 = 0 -> EARNED, x = 2 or 3; x*x == 2 -> EARNED, x = ±√2 exactly:")
    print("   the root is held as p + q·√d, not only as its 12-digit clamp.")
    plot = {"rows": [dict(q, name="s"), dict(q, name="area")],
            "claim": "(area == s*s) & (area - 2*s + 5 == 0)"}
    n = zfl.run(plot)["report"]["numeric"]
    assert n["disposition"] == "REFUTED" and not n.get("missing"), n
    plot["claim"] = "area == s*s & area - 5*s + 6 == 0"
    n = zfl.run(plot)["report"]["numeric"]
    assert n["solved"]["s"]["roots"] == ["2", "3"] and n["solved"]["area"]["roots"] == ["4", "9"], n
    print("   X measured over the reals: (X-1)*(X-1) + 4 == 0 -> REFUTED.")
    print("   The plot as a system, area == s*s & area - 2*s + 5 == 0 -> REFUTED;")
    print("   with area - 5*s + 6: s = 2 or 3 and area = 4 or 9, never the box [4, 9].")

def sec4e_a_system_whose_coefficients_are_known_within_tolerance():
    print("-" * 72)
    print("4e. A LINEAR SYSTEM WITH UNCERTAIN COEFFICIENTS (matrices, 2026-10-09)")
    import zflexamples as X
    ex = next(e for e in X.EXAMPLES if e["en"] == "a circuit whose parts are known within tolerance")
    n = zfl.run(ex["doc"])["report"]["numeric"]
    I, U = n["solved"]["I"], n["solved"]["U"]
    # independent: series circuit, I = V/(R1+R2), U = V*R2/(R1+R2), extremes at the corners
    assert (I["lo"], I["hi"]) == ("1/33", "1/27"), I
    assert (U["lo"], U["hi"]) == ("180/29", "220/31"), U
    assert I["prov"] == "earned" and sorted(I["from"]) == ["R1", "R2", "V"], I
    assert any("exact at the corners" in l for l in n["log"]), n["log"]
    # stage two (ZTL 62b71ea): the laws hold at every reading by construction
    assert n["disposition"] == "EARNED", n["disposition"]
    # and a measured quantity is not narrowed by the claim it is judged against
    sf = zfl.run({"rows": [{"name": "y", "means": "a measured length", "status": "verified",
                            "ground": "m1", "value": "[1,2]"},
                           {"name": "x", "means": "sought", "status": "unverified", "value": "?"}],
                  "claim": "(y >= 3/2) & (x == 1)"})["report"]["numeric"]
    assert sf["disposition"] == "OPEN", sf
    rk2 = zfl.run({"rows": [{"name": "p", "means": "a part", "status": "verified", "ground": "g",
                             "value": "[1/2,2]"},
                            {"name": "x", "means": "sought", "status": "unverified", "value": "?"},
                            {"name": "y", "means": "sought", "status": "unverified", "value": "?"}],
                   "claim": "(x - p*y == 0) & (p*x + y == 1)"})["report"]["numeric"]
    # since ZTL ca17ad4 one rank-two parameter is SOLVED (it used to be refused, and the old
    # check matched the words "rank > 1", which the new log line also contains): read the range
    assert (rk2["solved"]["x"]["lo"], rk2["solved"]["x"]["hi"]) == ("2/5", "1/2"), rk2["solved"].get("x")
    print("   R1 in [90,110], R2 in [180,220] on 10 V: I in [1/33, 1/27], U in [180/29, 220/31] —")
    print("   exactly the corner hull, earned from the two datasheets and the supply;")
    print("   the report's log says so; a rank-two parameter is solved at its critical point;")
    print("   the laws come back EARNED, and (y >= 3/2) & (x == 1) with y measured in [1,2] is OPEN.")
    # 4f (ZTL 3a296b5): a name DEFINED by a product of toleranced quantities is narrowed — exactly
    # at the corners when multilinear, by the interval reading otherwise; never inside a system
    row = lambda n, v: {"name": n, "means": "a part", "status": "verified", "ground": "datasheet", "value": v}
    ask = lambda n: {"name": n, "means": "sought", "status": "unverified", "value": "?"}
    t = zfl.run({"rows": [row("R", "[99/10,101/10]"), row("C", "[19/2,21/2]"), ask("tau")],
                 "claim": "tau == R*C"})["report"]["numeric"]
    assert (t["solved"]["tau"]["lo"], t["solved"]["tau"]["hi"]) == ("1881/20", "2121/20"), t["solved"]
    assert any("multilinear, exact at the corners" in l for l in t["log"]), t["log"]
    pw = zfl.run({"rows": [row("V", "5"), row("R1", "[99/10,101/10]"), row("R2", "[99/10,101/10]"),
                           ask("I"), ask("U"), ask("P")],
                  "claim": "(V - U == I*R1) & (U == I*R2) & (P == I*I*R1)"})["report"]["numeric"]
    assert (pw["solved"]["P"]["lo"], pw["solved"]["P"]["hi"]) == ("12375/20402", "12625/19602"), pw["solved"]["P"]
    assert any("interval reading" in l for l in pw["log"]), pw["log"]
    print("   4f. x = p/(1+p^2), p in [1/2, 2] (rank two, 4e): [2/5, 1/2], the interior peak at p = 1;")
    print("   4f. tau == R*C with R, C boxed: [1881/20, 2121/20], exact at the corners;")
    print("       P == I*I*R1 after the system bounds I: [12375/20402, 12625/19602], an interval reading.")


def sec13_naive_sets_are_in_the_language():
    print("-" * 72)
    print("13. NAIVE SETS IN THE LANGUAGE (2026-11-05): cells become rows, the passport reads them")
    import time
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "ztlcore"))
    import znaive
    russell = {"rows": [], "sets": {"a": {"list": []}, "b": {"list": ["b"]},
                                    "R": {"abs": ["not", ["in", "x", "x"]]}}}
    r = zfl.run(dict(russell, claim="in(a, R) & ~in(b, R)"))
    assert r["ok"] and r["report"]["judge"]["disposition"] == "EARNED", r
    assert [(p["component"], p["kind"]) for p in r["report"]["passport"]] == [(["R_in_R"], "PARADOX")], r
    r = zfl.run(dict(russell, claim="R_in_R"))
    assert r["ok"] and r["report"]["judge"]["disposition"] == "OPEN", r["report"]["judge"]
    # the same verdicts as the kernel's own naive judge, on every cell of its four universes
    for name, ex in znaive.EXAMPLES.items():
        nv = znaive.check(ex)
        for st in nv["sets"]:
            for m in st["in"] + st["out"] + [q["member"] for q in st["quarantined"]]:
                cl = f"{m}_in_{st['set']}"
                rz = zfl.run({"rows": [], "sets": ex, "claim": cl})
                assert rz["ok"], (name, cl, rz["issues"])
                v = rz["report"]["judge"]["verdict"]
                want = "T" if m in st["in"] else "F" if m in st["out"] else "Z"
                assert v == want, (name, cl, v, want)
                if want == "Z":
                    kinds = {c: p["kind"] for p in rz["report"]["passport"] for c in p["component"]}
                    want_kind = next(q["passport"] for q in st["quarantined"] if q["member"] == m)
                    # an INPUT cell no definition reads is, in ZFL, simply an unverified row (no system to join)
                    plain_input = (want_kind == "INPUT" and cl not in kinds and any(
                        r_["name"] == cl and r_["status"] == "unverified" for r_ in zfl.coerce(
                            {"rows": [], "sets": ex, "claim": cl})["rows"]))
                    assert plain_input or kinds.get(cl) == want_kind or want_kind == "DOWNSTREAM", \
                        (name, cl, kinds.get(cl), want_kind)
    # the door: refusals are issues on `sets`, at once; coerce twice adds nothing twice
    deep = ["in", "x", "x"]
    for v in "abcdef":
        deep = ["all", v, ["or", ["in", v, "x"], deep]]
    t0 = time.process_time()
    for bad in ({"T": {"list": []}}, {"A": {"abs": ["in", "x", "ghost"]}}, "{not json",
                {f"s{i}": {"abs": deep} for i in range(8)}, {"abs": {"list": []}}):
        r = zfl.run({"rows": [], "sets": bad, "claim": "p"})
        assert not r["ok"] and "E_SETS" in [i["code"] for i in r["issues"]], (bad, r["issues"])
    assert time.process_time() - t0 < 2
    r = zfl.run({"rows": [{"name": "A_in_A", "means": "m", "status": "unverified"}],
                 "sets": {"A": {"list": []}}, "claim": "A_in_A"})
    assert not r["ok"] and "E_SETS" in [i["code"] for i in r["issues"]]
    d = zfl.coerce(dict(russell, claim="R_in_R"))
    assert len(zfl.coerce(d)["rows"]) == len(d["rows"]) == 3, d["rows"]
    # a person's own defined row may lean on a cell
    r = zfl.run({"rows": [{"name": "ok", "means": "a is in R and paid", "status": "defined",
                           "ground": "in(a, R) & paid"},
                          {"name": "paid", "means": "paid", "status": "verified", "ground": "inv-1"}],
                 "sets": russell["sets"], "claim": "ok"})
    assert r["ok"] and r["report"]["judge"]["verdict"] == "T", r
    print("   Russell's set: a ∈ R and b ∉ R EARNED, R ∈ R a PARADOX through the same passport as the Liar;")
    print("   every cell of znaive's four example universes reads the same in ZFL (T/F/Z and the passport);")
    print("   bad names, unknown names, broken JSON, an oversized universe, a name clash: E_SETS, at once.")

def sec14_the_model_chain_moves_on():
    if _no_translator("sec14_the_model_chain_moves_on"):
        return
    print("-" * 72)
    print("14. THE MODEL CHAIN (2026-11-05): Groq first, every model in turn, a limit moves on at once")
    import providers
    import translator
    calls, real = [], providers.chat
    have = {"groq", "nvidia"}
    real_avail = providers.available
    providers.available = lambda: [{"provider": p, "has_key": p in have} for p in providers.PROVIDERS]

    def fake(script):
        def chat(messages, provider, model="", key="", temperature=0.2, wait_on_limit=True):
            calls.append((provider, model, wait_on_limit))
            outcome = script.get((provider, model), "ok")
            if outcome != "ok":
                raise providers.ProviderError(outcome)
            return f"answer from {provider}/{model}"
        return chat
    try:
        g = providers.MODELS["groq"]
        providers.chat = fake({("groq", g[0]): "HTTP 429: rate limit"})
        out = translator.llm([{"role": "user", "content": "q"}], {})
        assert out == f"answer from groq/{g[1]}" and calls == [("groq", g[0], False), ("groq", g[1], False)], calls
        calls.clear()
        providers.chat = fake({("groq", m): "HTTP 429: rate limit" for m in g})
        out = translator.llm([{"role": "user", "content": "q"}], {})
        assert out.startswith("answer from nvidia/") and [c[0] for c in calls] == ["groq"] * len(g) + ["nvidia"], calls
        assert all(c[2] is False for c in calls), "no attempt before the last may sleep on a limit"
        calls.clear()
        chain = translator._chain({})
        providers.chat = fake({k: "HTTP 429" for k in chain[:-1]})
        translator.llm([{"role": "user", "content": "q"}], {})
        assert len(calls) == len(chain) and calls[-1][2] is True, "the LAST attempt may wait on a limit"
        calls.clear()
        providers.chat = fake({k: "HTTP 410: Gone" for k in translator._chain({})})
        try:
            translator.llm([{"role": "user", "content": "q"}], {})
            raise AssertionError("all failed, yet an answer")
        except translator.TranslatorError as e:
            assert all(m in str(e) for m in g), str(e)          # every refusal named, not the last
        calls.clear()
        providers.chat = fake({("groq", g[0]): "HTTP 429"})
        try:
            translator.llm([{"role": "user", "content": "q"}], {"provider": "groq", "model": g[0]})
            raise AssertionError("a person's chosen model was replaced")
        except translator.TranslatorError:
            pass
        assert calls == [("groq", g[0], True)], calls
    finally:
        providers.chat, providers.available = real, real_avail
    print(f"   groq {g[0]} at its limit -> {g[1]} at once (no sleeping); all Groq at the limit -> NVIDIA;")
    print("   every model refusing -> a refusal naming each; a person's chosen model is never replaced.")

def sec15_a_convention_changes_the_order_never_the_verdict():
    """(2026-11-05) The `convention` column. Both sides: on a battery of documents the numeric disposition and polarity
    are the same with and without it, and the cures differ only measure <-> stipulate for that row; an empirical row
    beside it keeps 'measure'; a convention with 'sample' or without a value is refused (E_CONVENTION). Sabotage: a
    to_sheet that drops the token must break the cure check."""
    import copy
    print("-" * 72)
    print("§15 a convention changes the order, never the verdict")
    docs = [
        ({"rows": [{"name": "P", "status": "verified", "ground": "methods", "value": "[1/4,1/2]"}]}, "P == 1/2"),
        ({"rows": [{"name": "P", "status": "verified", "ground": "methods", "value": "[1/4,1/2]"}]}, "P >= 1/4"),
        ({"rows": [{"name": "P", "status": "unverified", "value": "[1/4,1/2]"}]}, "P > 1/2"),
        ({"rows": [{"name": "P", "status": "verified", "ground": "methods", "value": "[1/4,1/2]"},
                   {"name": "n", "status": "verified", "ground": "count", "value": "[30,50]"}]}, "P * n >= 10"),
    ]
    for doc, claim in docs:
        plain = copy.deepcopy(doc); plain["claim"] = claim
        conv = copy.deepcopy(plain); conv["rows"][0]["convention"] = True
        a, b = zfl.run(plain)["report"]["numeric"], zfl.run(conv)["report"]["numeric"]
        assert (a["disposition"], a.get("polarity")) == (b["disposition"], b.get("polarity")), (claim, a, b)
        assert [c.replace("measure P", "stipulate P") for c in a["next_check"]] == b["next_check"], (claim, a, b)
    both = {"rows": [{"name": "P", "status": "verified", "ground": "methods", "value": "[1/4,1/2]", "convention": True},
                     {"name": "n", "status": "verified", "ground": "count", "value": "[30,50]"}], "claim": "P * n >= 10"}
    cures = zfl.run(both)["report"]["numeric"]["next_check"]
    assert "stipulate P" in cures and "measure n" in cures, cures
    for bad in ({"rows": [{"name": "P", "status": "unverified", "value": "[0,1]", "convention": True, "sample": True}],
                 "claim": "P > 0"},
                {"rows": [{"name": "q", "status": "unverified", "convention": True}], "claim": "q"}):
        assert any(i["code"] == "E_CONVENTION" for i in zfl.validate(bad)), bad
    real = zfl.to_sheet
    zfl.to_sheet = lambda rows: real(rows).replace(" convention", "")         # sabotage: the token never travels
    try:
        assert "stipulate P" not in zfl.run(both)["report"]["numeric"]["next_check"]
    finally:
        zfl.to_sheet = real
    print("   same verdict with and without the column; 'stipulate' for the convention, 'measure' beside it;")
    print("   convention + separate measurements, or a convention with no value: E_CONVENTION; sabotage caught")


def sec16_a_lone_equals_is_read_by_the_types_of_its_sides():
    """(2026-11-05) `=` between numbers is numeric equality, between statements the biconditional, a statement against
    a number is refused (E_TYPE_EQ) — whatever else the document holds. Both sides: the equations of the catalogue
    read as before; `p = q` and `p = (x > 1)` are biconditionals even beside a quantity. Sabotage: the old
    per-document reading must fail the new cases."""
    print("-" * 72)
    print("§16 a lone '=' is read by the types of its sides")
    rows = [{"name": "p", "status": "unverified", "means": "a"}, {"name": "q", "status": "unverified", "means": "b"},
            {"name": "x", "status": "verified", "ground": "m", "value": "2", "means": "c"}]
    want = {"p = q": "p = q", "p = (x > 1)": "p = (x > 1)", "(x > 1) = p": "(x > 1) = p",
            "x = 2": "x == 2", "x - 1 = 1 & p": "x - 1 == 1 & p", "x * 3 = 6": "x * 3 == 6",
            "sum(x,x) = 4": "sum(x,x) == 4", "p = q & (x >= 1)": "p = q & (x >= 1)"}
    for c, n in want.items():
        assert zfl.normalise(c, rows) == n, (c, zfl.normalise(c, rows))
        assert zfl.run({"rows": rows, "claim": c})["ok"], c
    for c in ("p = x", "p = 5"):
        assert any(i["code"] == "E_TYPE_EQ" for i in zfl.validate({"rows": rows, "claim": c})), c
    # without any quantity a lone `=` between statements is the biconditional, as it always was
    assert zfl.normalise("p = q", rows[:2]) == "p = q"
    # verdicts: p = (x > 1) with x = 2 is p's own status; p = q over two Z rows is open
    r = zfl.run({"rows": rows, "claim": "p = (x > 1)"})["report"]
    assert r["numeric"]["disposition"] == "OPEN", r
    real = zfl.eq_kinds
    zfl.eq_kinds = lambda text, rows: [(m.start(), "unknown") for m in zfl._LONE_EQ.finditer(text)]   # sabotage
    try:
        assert zfl.normalise("p = q", rows) == "p == q"          # the old reading comes back ...
        assert not zfl.run({"rows": rows, "claim": "p = q"})["ok"]  # ... and the biconditional dies again
    finally:
        zfl.eq_kinds = real
    # whitespace inside a value is layout: "[0, 1]" reads as "[0,1]" (a blind formalization died three rounds on it)
    for v in ("[0, 1]", " [0 ,1] ", "[ 1/4 , 1/2 ]", [0, "inf"], ["1/4", "1/2"], [0, 10]):
        assert zfl.run({"rows": [{"name": "w", "status": "unverified", "value": v, "means": "m"}],
                        "claim": "w >= 0"})["ok"], v
    print("   numbers = numbers -> ==; statements = statements -> the biconditional, beside a quantity too;")
    print("   a statement = a number -> E_TYPE_EQ; the old per-document reading, as sabotage, is caught")


def sec17_a_clock_beside_a_numeric_claim_never_crashes():
    """(2026-11-05) A row with a clock (expires_on) and a claim that compares numbers made the time layer raise
    ("stray character '>'") on a document that had passed validation. Then the time layer read statements only and
    said so (W_EPOCH_NUMERIC). (2026-12-08) Now the numeric floor reads the claim across the clock: the clock's rows
    lose their ground at the event and the numeric disposition is read on both sides. Both sides of every fork:
    an expiring ground the claim leans on does not survive; a foreign clock survives; a statement claim still gets
    the statement floor; nothing crashes; the old warning is gone."""
    print("-" * 72)
    print("§17 a clock beside a numeric claim: read across the clock by the numeric floor")
    rows = [{"name": "cert", "means": "a certificate", "status": "verified", "ground": "story", "ground_kind": "certificate",
             "expires_on": "cert_end"},
            {"name": "cert_end", "means": "the end", "status": "unverified"},
            {"name": "fee", "means": "fee", "status": "unverified", "value": "?"},
            {"name": "paid", "means": "paid", "status": "unverified", "value": "?"},
            {"name": "ok", "means": "covered", "status": "unverified"}]
    for c in ("paid >= fee", "paid >= fee & ok = (paid >= fee)"):
        r = zfl.run({"rows": rows, "claim": c})
        assert r["ok"] and r["report"]["epoch"][0]["floor"] == "numeric", (c, r.get("issues"))
        assert not any(i["code"] == "W_EPOCH_NUMERIC" for i in r["issues"]), c
    for c in ("cert & ok", "cert -> ok"):
        r = zfl.run({"rows": rows, "claim": c})
        assert r["ok"] and "epoch" in r["report"] and "floor" not in r["report"]["epoch"][0], c
    clock = [{"name": "x", "status": "verified", "ground": "meter", "value": "[2,3]", "means": "x", "expires_on": "recal"},
             {"name": "recal", "status": "unverified", "means": "recalibration"},
             {"name": "y", "status": "verified", "ground": "ruler", "value": "[0,1]", "means": "y"}]
    def ep(c, rs=clock):
        r = zfl.run({"rows": rs, "claim": c})
        assert r["ok"], (c, r.get("issues"))
        return r["report"]["numeric"]["disposition"], r["report"]["epoch"][0]
    d, e = ep("x > 1")      # leans on the expiring ground: EARNED before, ON CREDIT after, does not survive
    assert d == "EARNED" and e["before"]["disposition"] == "EARNED" and e["after"]["disposition"] == "ON CREDIT" \
        and e["survives"] is False, e
    d, e = ep("y < 2")      # a foreign clock: the claim does not read x, the verdict survives
    assert d == "EARNED" and e["survives"] is True, e
    cert = [dict(rows[0]), dict(rows[1]), {"name": "x", "status": "verified", "ground": "meter", "value": "[2,3]",
                                          "means": "x"}]
    d, e = ep("cert & x > 1", cert)   # a mixed claim: the expiring STATEMENT takes the numeric verdict down
    assert d == "EARNED" and e["after"]["disposition"] == "OPEN" and e["survives"] is False, e
    # sabotage: with the floor switched off, the old silence would be back and these asserts would fail
    print("   numeric claim + clock: read across it (EARNED -> ON CREDIT on its own ground; a foreign clock survives;")
    print("   a mixed claim falls with its expiring statement); statements: the statement floor, as before")


def sec18_a_comparison_can_be_named():
    """(2026-11-05) A defined row whose ground compares numbers names that comparison: the claim reads it where the
    name stands. Both sides: named or written out, the same verdict; a loop and a self-reference definition leaning on
    a comparison row are refused (E_COMPARE_ROW); a liar with no comparison is still the passport office's. Sabotage:
    without the expansion the named form is refused again."""
    print("-" * 72)
    print("§18 a comparison can be named")
    base = [{"name": "x", "status": "verified", "ground": "m", "value": "2", "means": "a"},
            {"name": "y", "status": "verified", "ground": "m", "value": "5", "means": "b"},
            {"name": "p", "status": "unverified", "means": "p"}]
    big = {"name": "big", "status": "defined", "ground": "x > 1", "means": "x exceeds 1"}
    both = {"name": "both", "status": "defined", "ground": "big & (y > 4)", "means": "both hold"}
    for named, written in (("big", "x > 1"), ("p = big", "p = (x > 1)"), ("both & p", "((x > 1) & (y > 4)) & p")):
        a = zfl.run({"rows": base + [big, both], "claim": named})
        b = zfl.run({"rows": base, "claim": written})
        assert a["ok"] and b["ok"], (named, a.get("issues"))
        assert a["report"]["numeric"]["disposition"] == b["report"]["numeric"]["disposition"], (named, written)
    loop = [{"name": "u", "status": "defined", "ground": "v & (x > 1)", "means": "m"},
            {"name": "v", "status": "defined", "ground": "u & (y > 1)", "means": "m"}]
    assert any(i["code"] == "E_COMPARE_ROW" for i in zfl.validate({"rows": base + loop, "claim": "u"}))
    mix = [big, {"name": "L", "status": "defined", "ground": "~Tr(L) & big", "means": "m"}]
    assert any(i["code"] == "E_COMPARE_ROW" for i in zfl.validate({"rows": base + mix, "claim": "L"}))
    liar = zfl.run({"rows": [{"name": "L", "status": "defined", "ground": "~Tr(L)", "means": "m"}], "claim": ""})
    assert liar["ok"] and liar["report"]["passport"][0]["kind"] == "PARADOX"
    real = zfl.expand_compares
    zfl.expand_compares = lambda text, rows: (text, False)                     # sabotage
    try:
        assert not zfl.run({"rows": base + [big], "claim": "big & (y > 4)"})["ok"] or \
            zfl.run({"rows": base + [big], "claim": "big & (y > 4)"})["report"]["numeric"]["disposition"] != "EARNED"
    finally:
        zfl.expand_compares = real
    print("   named or written out, one verdict; a loop or a liar leaning on a comparison: E_COMPARE_ROW; sabotage caught")


def sec19_ztl_i_degrees():
    """(2026-11-05) ZTL degrees in the language: a row's degree, the document's threshold and independence. Both sides:
    documents without a degree get no degree section and keep their verdicts; the Fréchet intervals; the three
    threshold outcomes; a told degree that the answer rests on holds the verdict ON CREDIT, one it does not rest on
    does not; independence lands inside; clean and dirty; refusals. Sabotage: dropping the credit cap is caught."""
    print("-" * 72)
    print("§19 ZTL degrees: a row's degree, thresholds, independence")
    A = {"name": "a", "status": "verified", "ground": "m", "degree": "0.3", "means": "a"}
    B = {"name": "b", "status": "verified", "ground": "m", "degree": "0.7", "means": "b"}

    def deg(doc):
        r = zfl.run(doc)
        assert r["ok"], r.get("issues")
        return r["report"].get("degree")
    assert deg({"rows": [dict(A, degree="")], "claim": "a"}) is None
    assert deg({"rows": [A, B], "claim": "a & b"})["interval"] == ["0", "3/10"]
    assert deg({"rows": [A, B], "claim": "a | b"})["interval"] == ["7/10", "1"]
    assert deg({"rows": [A, B], "claim": "a | b", "need": "0.6"})["verdict"] == "EARNED"
    assert deg({"rows": [A, B], "claim": "a & b", "need": "0.5"})["verdict"] == "REFUTED"
    d = deg({"rows": [A, B], "claim": "a & b", "need": "0.2"})
    assert d["verdict"] == "OPEN" and any("independence" in c for c in d["next_check"])
    d = deg({"rows": [A, B], "claim": "a & b", "independent": True, "need": "0.2"})
    assert d["independent"] == ["21/100", "21/100"] and d["verdict"] == "EARNED"
    # a told degree the answer rests on -> ON CREDIT; one it does not rest on -> no cap
    told = dict(A, status="unverified", ground="", degree="0.9")
    d = deg({"rows": [told, dict(B, degree="0.9")], "claim": "a & b", "need": "0.75"})
    assert d["verdict"] == "ON CREDIT" and d["polarity"] == "toward T" and d["rests_on_told"] == ["a"], d
    d = deg({"rows": [dict(A, status="unverified", ground=""), B], "claim": "a | b", "need": "0.6"})
    assert d["verdict"] == "EARNED" and "rests_on_told" not in d, d
    assert deg({"rows": [A], "claim": "a & ~a"})["interval"] == ["0", "0"]
    d = deg({"rows": [{"name": "z", "status": "unverified", "means": "z"}], "claim": "z | ~z", "need": "0.5"})
    assert d["interval"] == ["0", "1"] and d["if_stable"] == ["1", "1"]
    for bad in ({"rows": [dict(A, degree="1.5")], "claim": "a"}, {"rows": [dict(A, status="refuted")], "claim": "a"},
                {"rows": [A], "claim": "a", "need": "2"}):
        assert not zfl.run(bad)["ok"], bad
    real = zfl.degree_report

    def no_cap(doc, rows, claim):                                         # sabotage: the told degree goes uncapped
        out = real(doc, rows, claim)
        if out and out.get("verdict") == "ON CREDIT":
            out["verdict"] = "EARNED" if out.get("polarity") == "toward T" else "REFUTED"
        return out
    zfl.degree_report = no_cap
    try:
        d = deg({"rows": [told, dict(B, degree="0.9")], "claim": "a & b", "need": "0.75"})
        assert d["verdict"] != "ON CREDIT"
    finally:
        zfl.degree_report = real
    print("   no degree -> no section; Fréchet intervals; EARNED / REFUTED / OPEN at a threshold; a told degree")
    print("   that bears -> ON CREDIT, one that does not -> no cap; independence 21/100; refusals; sabotage caught")
    # THE JUDGE READS A DEGREE BY ITS PROJECTION (2026-11-05, the curator: "да, делай Z"): a verified row with a degree
    # strictly inside (0, 1) enters as Z; 1 -> T, 0 -> F; no degree -> its status as before; a told degree stays Z.
    def jd(doc):
        return zfl.run(doc)["report"]["judge"]["disposition"]
    assert jd({"rows": [A, B], "claim": "a & b"}) == "OPEN"                 # was EARNED: probability <= 3/10
    assert jd({"rows": [A, B], "claim": "a | b"}) == "OPEN"
    assert jd({"rows": [dict(A, degree="1"), B], "claim": "a"}) == "EARNED"
    assert jd({"rows": [dict(A, degree="0"), B], "claim": "a"}) == "REFUTED"
    assert jd({"rows": [dict(A, degree="[0.2, 1]"), B], "claim": "a"}) == "OPEN"
    assert jd({"rows": [dict(A, degree=""), B], "claim": "a & b"}) == "OPEN"   # b still 0.7
    assert jd({"rows": [dict(A, degree=""), dict(B, degree="")], "claim": "a & b"}) == "EARNED"
    assert zfl.to_marking([dict(A, status="unverified", ground="", degree="1")]) == {"a": "Z"}
    real_mark = zfl._row_mark
    zfl._row_mark = lambda r: zfl._MARK.get(r.get("status"), "Z")         # sabotage: the status read as truth
    try:
        assert jd({"rows": [A, B], "claim": "a & b"}) == "EARNED"           # the false EARNED comes back
    finally:
        zfl._row_mark = real_mark
    print("   the judge reads a degree by its projection: 0.3 & 0.7 -> OPEN (was a false EARNED), 1 -> T, 0 -> F;")
    print("   no degree -> the status as before; a told degree stays Z; sabotage (status read as truth) caught")
    # CHANCE APART (2026-11-05): a degree row is named as chance, never offered to check; the reverse pass holds it Z
    U = {"name": "c", "status": "unverified", "means": "c"}
    j = zfl.run({"rows": [A, B], "claim": "a & b"})["report"]
    assert j["judge"]["chance"] == ["a", "b"] and "what_to_check" not in j
    assert "verify" not in j["judge"]["why"] and "no check settles it" in j["judge"]["why"], j["judge"]["why"]
    j = zfl.run({"rows": [A, U], "claim": "a | c"})["report"]
    w = j["what_to_check"]
    assert j["judge"]["chance"] == ["a"] and "verify ['c']" in j["judge"]["why"], j["judge"]["why"]
    assert w["EARNED"]["possible"] == [["c"]] and w["REFUTED"]["possible"] == [] and w["REFUTED"]["no_possible_set"], w
    j = zfl.run({"rows": [U, dict(U, name="d")], "claim": "c & d"})["report"]          # the other side: no chance
    assert "chance" not in j["judge"] and j["what_to_check"]["EARNED"]["possible"] == [["c", "d"]]
    real_wtc = zfl.what_to_check
    zfl.what_to_check = lambda claim, m, unv, hold=(): real_wtc(claim, m, unv)       # sabotage: hold ignored
    try:
        assert zfl.run({"rows": [A, U], "claim": "a | c"})["report"]["what_to_check"]["EARNED"]["possible"] != [["c"]]
    finally:
        zfl.what_to_check = real_wtc
    print("   chance apart: named, never offered to check, held Z in the reverse pass; sabotage (hold ignored) caught")
    # PARTIAL INDEPENDENCE (2026-11-06): groups independent of one another, the joint inside a group unknown
    H = [dict(A, name=x, degree="0.5", means=x) for x in ("a", "b", "c")]
    gdoc = {"rows": H, "claim": "a & b & c", "independent": [["a", "b"], ["c"]], "need": "0.2"}
    d = deg(zfl.coerce(gdoc))
    assert d["interval"] == ["0", "1/2"] and d["independent"] == ["0", "1/4"], d          # between Fréchet and 1/8
    assert d["verdict"] == "OPEN" and d["next_check"] == ["the joint inside the group a, b (still unknown)"], d
    assert deg(zfl.coerce(dict(gdoc, independent='[["a", "b"], ["c"]]')))["independent"] == ["0", "1/4"]
    assert deg(zfl.coerce(dict(gdoc, independent=[["a"], ["b"], ["c"]])))["independent"] == ["1/8", "1/8"]
    assert deg(zfl.coerce(dict(gdoc, independent=True)))["independent"] == ["1/8", "1/8"]      # true unchanged
    assert "independent" not in deg(zfl.coerce(dict(gdoc, independent=False)))
    for bad in ([["a"], ["zz"]], [["a", "b"], ["b", "c"]], "maybe", [[]]):
        r = zfl.run(zfl.coerce(dict(gdoc, independent=bad)))
        assert not r["ok"] and any(i["code"] == "E_INDEPENDENT" for i in r["issues"]), (bad, r.get("issues"))
    assert "in no group" in deg(zfl.coerce(dict(gdoc, independent=[["a"], ["b"]])))["refused"]
    real_g = zfl.zdegree.degree_groups
    zfl.zdegree.degree_groups = lambda f, dg, groups, **k: zfl.zdegree.degree_independent(f, dg)  # sabotage: groups ignored
    try:
        assert deg(zfl.coerce(gdoc))["independent"] != ["0", "1/4"]
    finally:
        zfl.zdegree.degree_groups = real_g
    print("   partial independence: groups [a, b] | [c] give a & b & c in [0, 1/4] (Fréchet [0, 1/2], all independent")
    print("   1/8); JSON text accepted; true unchanged; bad groups E_INDEPENDENT; an atom in no group refused; sabotage")
    # A SEARCH THAT FOUND NOTHING PROVES NO "NONE" (2026-11-06; Pell 61: no root with 1 <= y <= 10^6, and one exists)
    S = lambda kind: {"name": "no_root", "status": "verified", "ground": "search_y_le_1e6", "ground_kind": kind,
                      "means": "x^2 - 61 y^2 = 1 has no root"}
    r = zfl.run(zfl.coerce({"rows": [S("search")], "claim": "no_root"}))
    j = r["report"]["judge"]
    assert r["ok"] and j["disposition"] == "OPEN" and j["search_not_proof"] == ["no_root"], j
    assert "chance" not in j and r["report"]["what_to_check"]["EARNED"]["possible"] == [["no_root"]]
    assert any(i["code"] == "W_SEARCH_NOT_PROOF" for i in r["issues"])
    r = zfl.run(zfl.coerce({"rows": [S("document")], "claim": "no_root"}))                 # the other side
    assert r["report"]["judge"]["disposition"] == "EARNED" and "search_not_proof" not in r["report"]["judge"]
    assert not any(i["code"] == "W_SEARCH_NOT_PROOF" for i in r["issues"])
    r = zfl.run(zfl.coerce({"rows": [dict(S("search"), status="unverified", ground="")], "claim": "no_root"}))
    assert not any(i["code"] == "W_SEARCH_NOT_PROOF" for i in r["issues"])                  # only verified rows
    real_m = zfl._row_mark
    zfl._row_mark = lambda row: zfl._MARK.get(row.get("status"), "Z")                   # sabotage: search read as proof
    try:
        assert zfl.run(zfl.coerce({"rows": [S("search")], "claim": "no_root"}))["report"]["judge"]["disposition"] == "EARNED"
    finally:
        zfl._row_mark = real_m
    print("   a search that found nothing: the row is read as not verified (OPEN, W_SEARCH_NOT_PROOF, offered to")
    print("   prove); the same row on a document EARNED; sabotage (search read as proof) caught")
    # CLASSICAL REASONING IS SAFE only where every statement read is clean (2026-11-06, ZAxiomsRead)
    C = lambda n, **k: dict({"name": n, "status": "verified", "ground": "m", "means": n}, **k)
    cs = lambda rows, claim: zfl.run(zfl.coerce({"rows": rows, "claim": claim}))["report"]["judge"].get("classical_safe")
    assert cs([C("a"), C("b", status="refuted")], "a | b") is True
    assert cs([C("a"), {"name": "c", "status": "unverified", "means": "c"}], "a & c") is None    # a dirty input
    assert cs([C("a", degree="0.5")], "a") is None and cs([C("a", ground_kind="search")], "a") is None
    print("   classical_safe: set when every statement read is T or F; not with a dirty, chance or searched input")
    try:
        import backread
    except ImportError:                                                     # the mirror lives in the studio only
        return
    # THE MIRROR'S CLAIM NOTE, NARROWED (2026-11-05): not for numeric or degree claims; the original a ^ b case stays
    assert backread.факты({"rows": [U, dict(U, name="d")], "claim": "c ^ d"})["claim_bypassed_passport"] is True
    assert backread.факты({"rows": [A, B], "claim": "a & b"})["claim_bypassed_passport"] is False
    import zflexamples as X
    hits = {}
    for e in X.EXAMPLES:
        if backread.факты(e["doc"])["claim_bypassed_passport"]:
            hits[e.get("kind")] = hits.get(e.get("kind"), 0) + 1
    assert not hits.get("numbers") and not hits.get("audit") and not hits.get("paradox"), hits
    print(f"   the mirror's claim note: a ^ b on unverified rows yes, degrees no; over the catalogue {hits}")


def sec22_a_system_with_sin_cos_tan_in_a_search_region():
    """(2026-11-08, the curator: "sin/cos в ZFL — не забудь"; "если знаешь как улучшить — делай") Systems with the
    trigonometric functions, judged by the same exact readings (zfunc's sin/cos with ztrigcert's Lean witnesses).
    Both sides: the circle meets y = sin 2x twice in [-2, 2]² — COMPLETE, both checked in floats; y = tan x,
    x + y = 1 over a region holding pi/2 (where cos = 0) — not exhausted, the solution found stays LOCAL; the circle
    only TOUCHES y = cos x at (0, 1) (a singular Jacobian: no cube can be certified, no box near it excluded) —
    OPEN, nothing claimed, said as searched (W_REGION_UNUSED's second meaning). MEASURED 2026-11-08: the sin system
    took 30 s (exact sin/cos readings in Newton's steps, Fraction's gcd); with Newton in floats (zsystem._ff, a
    proposal only) and the series in integers (zfunc._sc_series, ztrigcert.cert) 0.12 s; the touching case > 10 min
    before, 1.8 s now."""
    import math
    from fractions import Fraction
    print("-" * 72)
    print("§22 a system with sin, cos, tan in a search region")
    U = lambda n, v="?": {"name": n, "means": n, "status": "unverified", "value": v}
    R = lambda: [U("x", "? in [-2, 2]"), U("y", "? in [-2, 2]")]
    r = zfl.run({"rows": R(), "claim": "x*x + y*y = 1 & y = sin(2*x)"})
    n = r["report"]["numeric"]
    assert n["disposition"] == "EARNED" and n["system"]["complete"] and n["system"]["solutions"] == 2, n
    assert any(i["code"] == "W_SYSTEM_ALL" for i in r["issues"])
    for c in n["system"]["certificates"]:
        x, y = (float(Fraction(v)) for v in c["centre"])
        assert abs(x * x + y * y - 1) < 1e-6 and abs(y - math.sin(2 * x)) < 1e-6, (x, y)
    print("   the circle meets y = sin 2x in [-2,2]²: COMPLETE, 2 solutions, each checked in floats")
    r = zfl.run({"rows": R(), "claim": "y = tan(x) & x + y = 1"})
    n = r["report"]["numeric"]
    assert n["disposition"] == "EARNED" and not n["system"]["complete"], n
    assert any(i["code"] == "W_SYSTEM_LOCAL" for i in r["issues"])
    assert not any(i["code"] == "W_SYSTEM_ALL" for i in r["issues"])
    print("   y = tan x, x + y = 1 over a region holding pi/2: a LOCAL answer, no complete claim")
    r = zfl.run({"rows": R(), "claim": "x*x + y*y = 1 & y = cos(x)"})
    n = r["report"]["numeric"]
    assert n["disposition"] == "OPEN", n
    w = [i for i in r["issues"] if i["code"] == "W_REGION_UNUSED"]
    assert w and "searched but not exhausted" in w[0]["hint"], r["issues"]
    print("   the circle touching y = cos x at (0, 1): OPEN, said as searched, nothing claimed")


def sec23_one_unknown_in_a_search_region():
    """(2026-11-08, the curator's order: the weaknesses first) ONE unknown with its region `x = ? in [a, b]` and one
    equation, where the exact solver PROVED nothing: the region is exhausted the same way as a system's (zsystem,
    d = 1) and the answer is COMPLETE. Both sides: x = cos x in [0, 2] — the one root (Dottie's number), checked in
    floats; x·eˣ = 1 in [0, 3] — the omega constant; x³ − 2x = 0.1 in [−4, 4] — THREE certified intervals where the
    solver had only `≈` approximations; x = cos x in [2, 3] — none, REFUTED; an exact answer is kept to its values IN
    the region (x² = 2 in [0, 10] -> √2; in [5, 6] -> REFUTED, W_REGION_FILTERED); without a region x = cos x stays OPEN (nothing claimed). Sabotage: a forged interval
    that misses the root is refused by the exact check."""
    import math
    from fractions import Fraction
    import zsystem
    print("-" * 72)
    print("§23 one unknown in a search region")
    U = lambda n, v="?": {"name": n, "means": n, "status": "unverified", "value": v}

    def roots(v, claim):
        r = zfl.run({"rows": [U("x", v)], "claim": claim})
        n = r["report"]["numeric"]
        bx = [tuple(Fraction(t) for t in b.strip("[]").split(", ")) for b in ((n.get("solved") or {}).get("x") or {})
              .get("roots", []) if b.startswith("[")]
        return r, n, bx
    r, n, bx = roots("? in [0, 2]", "x = cos(x)")
    assert n["disposition"] == "EARNED" and n["system"]["complete"] and len(bx) == 1, n
    assert any(i["code"] == "W_SYSTEM_ALL" for i in r["issues"])
    c = float(sum(bx[0]) / 2)
    assert abs(c - math.cos(c)) < 1e-9 and bx[0][1] - bx[0][0] < Fraction(1, 10 ** 5), bx
    r, n, bx = roots("? in [0, 3]", "x*exp(x) = 1")
    assert n["disposition"] == "EARNED" and len(bx) == 1 and abs(float(sum(bx[0]) / 2) - 0.5671432904) < 1e-8, n
    r, n, bx = roots("? in [-4, 4]", "x*x*x - 2*x = 0.1")
    assert n["disposition"] == "EARNED" and n["system"]["complete"] and len(bx) == 3, n
    for b in bx:
        c = float(sum(b) / 2)
        assert abs(c ** 3 - 2 * c - 0.1) < 1e-9, bx
    print("   x = cos x in [0,2]: one root ~0.739085; x·eˣ = 1: omega; x³ − 2x = 0.1: three certified intervals")
    r, n, bx = roots("? in [2, 3]", "x = cos(x)")
    assert n["disposition"] == "REFUTED" and n["verdict"] == "F", n
    r, n, bx = roots("? in [-10, 10]", "x*x = 2")
    assert n["disposition"] == "EARNED" and n["solved"]["x"]["roots"] == ["-√2", "√2"], n
    assert any(i["code"] == "W_REGION_FILTERED" for i in r["issues"])
    r, n, bx = roots("?", "x = cos(x)")
    assert n["disposition"] == "OPEN" and not bx, n
    print("   none in [2,3]: REFUTED; the exact ±√2 kept in [-10, 10] (W_REGION_FILTERED); no region: OPEN")
    import znumjudge as ZJ
    qs = ZJ.parse_quantities("x=? credit")[0]
    law = [ZJ._parse_arith("(x) - (cos(x))", qs)]
    forged = {"centre": ["1"], "radius": "1/1024", "Y": [["1/2"]], "Z": [["2"]]}
    assert not zsystem.check(law, ["x"], qs, forged)[0]
    print("   sabotage: a forged interval around 1 (the root is ~0.739) is refused by the exact check")
    # THE SHAKEDOWN (2026-11-08): two answers that were wrong
    r, n, bx = roots("? in [-100, 100]", "cos(x) = 0.99")
    a = math.acos(0.99)
    true = sorted(s * a + 2 * math.pi * k for k in range(-20, 21) for s in (1, -1) if abs(s * a + 2 * math.pi * k) <= 100)
    cs = [float(sum(b) / 2) for b in bx]
    assert n["system"]["complete"] and len(bx) == len(true) == 62, (len(bx), len(true))
    assert cs == sorted(cs) and all(abs(c - t) < 1e-6 for c, t in zip(cs, true)), cs[:3]
    print("   cos x = 0.99 in [-100, 100]: 62 solutions, as there are (was: 64 — two certified OUTSIDE the region), sorted")
    r, n, bx = roots("? in [5, 6]", "x*x = 2")
    assert n["disposition"] == "REFUTED" and n["verdict"] == "F", n
    assert any(i["code"] == "W_REGION_FILTERED" for i in r["issues"])
    r, n, bx = roots("? in [0, 10]", "x*x = 2")
    assert n["disposition"] == "EARNED" and n["solved"]["x"]["roots"] == ["√2"], n
    r, n, bx = roots("? in [0, 10]", "x - 10 = 20")
    assert n["disposition"] == "REFUTED" and n["verdict"] == "F", n
    print("   an exact answer outside the region (x*x = 2 in [5, 6], x - 10 = 20 in [0, 10]): REFUTED there; "
          "x*x = 2 in [0, 10]: only √2 (was: ±√2, the region ignored)")


def sec24_an_implicit_law_with_parameters_and_scientific_numbers():
    """(2026-11-08, the curator's shakedown: "Правь и выкатывай") Two gaps the live studio showed. THE IMPLICIT LAW: one
    unknown with its region and REAL PARAMETERS — the fan of the blind test — was OPEN; the kernel's implicit judge
    answers it: for every parameter value in the box, exactly one solution, within [lo, hi] (existence by the law's
    opposite signs on both sides of the kept run). Both sides: the fan's operating point, every sampled parameter's
    float root inside the interval; x + x³ = a with a in [−0.5, 0.5] and x in [0, 1] — no root for a < 0, so only the
    enclosure is said (OPEN, existence not shown). SCIENTIFIC NOTATION: `4.5e-05` in a value or the claim was accepted
    by the validator and died in the reader (E_UNREADABLE at the claim); now read exactly."""
    import math
    import random
    from fractions import Fraction
    print("-" * 72)
    print("§24 an implicit law with parameters; scientific numbers")
    U = lambda n, v="?": {"name": n, "means": n, "status": "unverified", "value": v}
    rows = [U("pmax", "[44.16, 51.84]"), U("Qmax", "[0.038, 0.042]"), U("K", "[27200, 36800]"), U("Q", "? in [0, 0.06]")]
    r = zfl.run({"rows": rows, "claim": "pmax*(1 - Q/Qmax) - K*Q*Q = 0"})
    n = r["report"]["numeric"]
    assert n["disposition"] == "ON CREDIT" and n["verdict"] == "T", n
    assert n["implicit"]["unique"] and n["implicit"]["exists"], n["implicit"]
    assert any(i["code"] == "W_IMPLICIT" for i in r["issues"])
    lo, hi = Fraction(n["solved"]["Q"]["lo"]), Fraction(n["solved"]["Q"]["hi"])
    rnd = random.Random(20261108)
    for _ in range(40):
        pm, qm, k = rnd.uniform(44.16, 51.84), rnd.uniform(0.038, 0.042), rnd.uniform(27200, 36800)
        # pmax − pmax·Q/Qmax − K·Q² = 0: the positive root
        a, b, c = -k, -pm / qm, pm
        q0 = (-b - math.sqrt(b * b - 4 * a * c)) / (2 * a)
        assert float(lo) - 1e-12 <= q0 <= float(hi) + 1e-12, (q0, float(lo), float(hi))
    print(f"   the fan: exactly one Q for every parameter, within [{float(lo):.6f}, {float(hi):.6f}]; 40 sampled roots inside")
    r = zfl.run({"rows": [U("x", "? in [0, 1]"), U("a", "[-0.5, 0.5]")], "claim": "x + x*x*x = a"})
    n = r["report"]["numeric"]
    assert n["disposition"] == "OPEN" and not n["implicit"]["exists"], n
    print("   x + x³ = a, a in [−0.5, 0.5], x in [0, 1]: OPEN, only the enclosure (no root for a < 0)")
    r = zfl.run({"rows": [U("x", "? in [0, 1]"), U("a", "[-0.5, 0.5]")], "claim": "x = a"})
    n = r["report"]["numeric"]
    assert n["disposition"] == "OPEN" and n["verdict"] == "Z", n                  # was ON CREDIT, x in [-1/2, 1/2]
    assert Fraction(n["solved"]["x"]["lo"]) >= 0 and Fraction(n["solved"]["x"]["hi"]) <= Fraction(1, 2) + Fraction(1, 10 ** 9)
    print("   x = a, a in [−0.5, 0.5], x in [0, 1]: OPEN within [0, 1/2] (was ON CREDIT with x in [−1/2, 1/2], outside)")
    r = zfl.run({"rows": [U("a", "[4.5e-05, 5.5e-05]"), U("x")], "claim": "x = a*2e3"})
    assert r["ok"] and r["report"]["numeric"]["solved"]["x"]["lo"] == "9/100", r
    r = zfl.run({"rows": [U("x2e3", "?")], "claim": "x2e3 = 1.5E2"})
    assert r["ok"] and r["report"]["numeric"]["solved"]["x2e3"]["lo"] == "150", r
    print("   4.5e-05 in a value and 2e3 in the claim read exactly; the name x2e3 stays a name")


def sec25_the_red_team_on_regions():
    """(2026-11-08, the shakedown's red team) Four answers that were wrong or empty, now right. x + y = 3 & x·y = 2 in
    [-1e9, 1e9]² — every default Newton start had x = y, where this Jacobian is singular, and an elimination raised
    ZeroDivisionError and took the region search down: now COMPLETE, (1, 2) and (2, 1). exp(x) = 1e300 in [0, 1000] —
    an OverflowError in exp(1000) took it down, and Y = 1/J ~ 1e-300 was rounded to 0 on an absolute grid: now
    COMPLETE, x ≈ 690.7755. cos(x) = 0.99 in [-1e6, 1e6] — not exhausted (honestly), every listed root in the region."""
    import math
    from fractions import Fraction
    print("-" * 72)
    print("§25 the red team on search regions")
    U = lambda n, v="?": {"name": n, "means": n, "status": "unverified", "value": v}
    cs = lambda b: float(sum(Fraction(t) for t in b.strip("[]").split(", ")) / 2)
    r = zfl.run({"rows": [U("x", "? in [-1e9, 1e9]"), U("y", "? in [-1e9, 1e9]")], "claim": "x + y = 3 & x*y = 2"})
    n = r["report"]["numeric"]
    assert n["disposition"] == "EARNED" and n["system"]["complete"] and n["system"]["solutions"] == 2, n
    pts = sorted(zip(map(cs, n["solved"]["x"]["roots"]), map(cs, n["solved"]["y"]["roots"])))
    assert all(abs(a - b) < 1e-9 for p, q in zip(pts, [(1, 2), (2, 1)]) for a, b in zip(p, q)), pts
    r = zfl.run({"rows": [U("x", "? in [0, 1000]")], "claim": "exp(x) = 1e300"})
    n = r["report"]["numeric"]
    assert n["disposition"] == "EARNED" and n["system"]["complete"] and n["system"]["solutions"] == 1, n
    assert abs(cs(n["solved"]["x"]["roots"][0]) - 300 * math.log(10)) < 1e-6, n["solved"]
    r = zfl.run({"rows": [U("x", "? in [-1000000, 1000000]")], "claim": "cos(x) = 0.99"})
    n = r["report"]["numeric"]
    assert not n["system"]["complete"] and all(abs(cs(b)) <= 1e6 for b in n["solved"]["x"]["roots"]), n["system"]
    print("   x + y = 3 & x·y = 2 in [-1e9, 1e9]²: both solutions; exp(x) = 1e300: x ≈ 690.7755; cos x = 0.99 in "
          "[-1e6, 1e6]: not exhausted, said")


def sec4b_every_example_runs_and_json_types_are_taken_as_they_come():
    print("-" * 72)
    print("4b. THE CATALOGUE, AND WHAT ARRIVES FROM A MODEL")
    import zflexamples as X
    kinds = {}
    for e in X.EXAMPLES:
        r = zfl.run(e["doc"])
        assert r["ok"], (e["en"], r["issues"])
        kinds.setdefault(e["kind"], 0)
        kinds[e["kind"]] += 1
    print(f"   {len(X.EXAMPLES)} examples, all validating and running: {kinds}")
    # THE PUBLISHED PROMISE. §7 of the paradox docket (v1.1, DOI
    # 10.5281/zenodo.21916017) tells the reader the studio holds this
    # paper's entire collection and names the cases. A studio missing one
    # of them does not have a gap — it makes an issued paper false. So the
    # list is checked here, by the names the v1 studio used, which are the
    # names the paper quotes.
    # The studio's own example set (ztlstudio.EXAMPLES) exists only in the studio tree; in ZTL this check says so.
    if _ilu.find_spec("ztlstudio") is None:
        print("   NOT RUN in this tree: the docket cross-check needs ztlstudio.EXAMPLES (studio tree only)")
    else:
        import ztlstudio
        promised = {e["name"] for e in ztlstudio.EXAMPLES}
        present = {e.get("paper") for e in X.EXAMPLES if e.get("paper")}
        print(f"   cases the docket promises: {len(promised)}, present: "
              f"{len(present & promised)}")
        assert promised <= present, sorted(promised - present)
    assert set(kinds) == set(X.KINDS)
    print("   An example is a promise about the machine, so a broken one may")
    print("   not ship. This caught a real crash on the first run: a row with")
    print("   value `?` was being turned into the ledger claim `b == ?`,")
    print("   which the sheet parser rightly refused — a question is not a")
    print("   claim about a value.")
    # a model writes JSON, and JSON has JSON's types
    doc = {"rows": [{"name": "a", "means": "x", "status": "verified",
                     "ground": "inv-1", "value": 3000, "unit": "RUB"},
                    {"name": "cap", "means": "y", "status": "verified",
                     "ground": "c", "value": 5000, "unit": "RUB"}],
           "claim": "a <= cap"}
    r = zfl.run(doc)
    print(f"   values arriving as NUMBERS: {r['report']['numeric']['sheet']}")
    assert r["ok"] and r["report"]["numeric"]["disposition"] == "EARNED"
    print("   `\"value\": 3000` is not wrong of a model or of a caller, and it")
    print("   crashed the validator the first time the AI filled the table.")
    print("   Types are coerced once at the door instead of defensively in")
    print("   twenty places.")


def sec5_the_spec_can_build_the_form_and_the_page():
    print("-" * 72)
    print("5. ONE SPEC BEHIND THE FORM, THE VALIDATOR AND THE PAGE")
    for lang in ("en", "ru"):
        spec = zfl.form_spec(lang)
        cols = spec["columns"]
        assert len(cols) == len(zfl.COLUMNS)
        assert all(c["label"] and c["help"] for c in cols)
        widgets = sorted({c["widget"] for c in cols})
        print(f"   {lang}: {len(cols)} columns, widgets {widgets}")
        for c in cols:
            if c["widget"] in ("choice", "multi"):
                assert c["options"] and all(o["label"] for o in c["options"])
    req = [c["key"] for c in zfl.form_spec()["columns"] if c["required"]]
    cond = [c["key"] for c in zfl.form_spec()["columns"]
            if c["required_when"]]
    print(f"   always required: {req}   required in context: {cond}")
    assert req == ["name", "status"] and cond == ["ground"]
    print("   The widget follows from the column's TYPE, so a dropdown, a")
    print("   toggle and a stepper are not decisions the front-end makes —")
    print("   they are read off the same table that the validator enforces")
    print("   and the reference page will describe. Add a column here and")
    print("   it appears in all three, or in none of them.")




def sec7_the_ground_gate_demotes_phantom_words():
    """Ворота оснований (2026-08-27). Три инварианта, каждый — прогон:
    без реестра поведение прежнее; слово-фантом при реестре НЕ зарабатывает
    и падает в кредит, поимённо; настоящее основание из реестра стоит."""
    print("\n### 7. The ground gate: a phantom word must not earn")
    doc = {"rows": [
        {"name": "p", "means": "x", "status": "verified",
         "ground": "СЛОВО-ФАНТОМ"},
        {"name": "q", "means": "y", "status": "verified", "ground": "inv-17"}],
        "claim": "p & q"}
    a = zfl.run(doc)
    ja = a["report"]["judge"]
    assert (ja["verdict"], ja["grade"]) == ("T", "hereditary")
    assert "demoted_grounds" not in a["report"]          # без реестра — как раньше
    b = zfl.run(doc, ground_registry={"inv-17"})
    jb = b["report"]["judge"]
    assert jb["verdict"] == "F" and jb["disposition"] == "OPEN"
    assert b["report"]["demoted_grounds"] == ["p"]       # поимённо
    c = zfl.run({"rows": [doc["rows"][1]], "claim": "q"},
                 ground_registry={"inv-17"})
    jc = c["report"]["judge"]
    assert (jc["verdict"], jc["grade"]) == ("T", "hereditary")
    print("   without a registry: byte-identical behaviour;")
    print("   with one: the phantom is demoted BY NAME and the verdict")
    print("   honestly falls OPEN; a registered ground still earns.")

def sec7b_the_receipt_tells_what_was_said_from_what_was_done():
    """The tier travels into the receipt (2026-09-24). Until then run() issued
    its receipt BEFORE computing the stipulation tag, and hashed a tiered
    registry by its names alone — so the same table under "log:story" and
    under "log:act" gave receipts equal to the byte."""
    import warrant_receipt as wr
    print("\n### 7b. The receipt tells what was said from what was done")
    doc = {"rows": [
        {"name": "done", "means": "the agent's own log says it did it",
         "status": "verified", "ground": "log"},
        {"name": "ok", "means": "the grant verifies", "status": "verified",
         "ground": "grant"}],
        "claim": "done & ok"}
    said_reg, acted_reg = {"log": "story", "grant": "place"}, {"log": "act", "grant": "place"}
    said, acted = zfl.run(doc, ground_registry=said_reg), zfl.run(doc, ground_registry=acted_reg)
    rs, ra = said["report"]["receipt"], acted["report"]["receipt"]
    assert [x["name"] for x in said["report"]["on_stipulation"]] == ["done"]
    assert rs["on_stipulation"] == ["done"], rs["on_stipulation"]
    assert ra["on_stipulation"] is None
    assert rs["registry"]["digest"] != ra["registry"]["digest"]
    assert rs["digest"] != ra["digest"]
    assert wr.verify(rs) and wr.verify(ra)
    # the receipt run() issues is the one anybody issues from its report
    assert rs == wr.receipt(said, doc, "", ground_registry=said_reg)
    # a plain set carries no tiers and hashes exactly as before
    flat = zfl.run(doc, ground_registry={"log", "grant"})["report"]["receipt"]
    assert flat["registry"]["digest"] == wr._sha(wr._canon(["grant", "log"]))
    assert flat["on_stipulation"] is None
    print("   story and act give different receipts; the tag is in the one")
    print("   run() issues, equal to a receipt issued from outside; a registry")
    print("   without tiers hashes as it always did.")

def sec7c_number_claims_carry_their_verdict_and_the_root_is_read():
    """Two organs that were built and not reached (2026-09-24): the receipt
    of a number claim carried no verdict at all, and `sqrt` — in the core
    since 2026-09-21 — was refused by the language as an undeclared row."""
    print("\n### 7c. A number claim's receipt carries its verdict; the root is read")
    sheet = {"claim": "paid <= fee", "rows": [
        {"name": "fee", "means": "the fee", "status": "verified", "ground": "inv-1", "value": "100"},
        {"name": "paid", "means": "what was paid", "status": "verified", "ground": "bank-2", "value": "80"}]}
    v = zfl.run(sheet)["report"]["receipt"]["verdict"]
    assert (v["value"], v["disposition"], v["grade"]) == ("T", "EARNED", "hereditary"), v
    credit = {"claim": "paid <= fee", "rows": [
        {"name": "fee", "means": "the fee", "status": "verified", "ground": "inv-1", "value": "100"},
        {"name": "paid", "means": "not documented", "status": "unverified", "value": "120"}]}
    v = zfl.run(credit)["report"]["receipt"]["verdict"]
    assert (v["value"], v["disposition"], v.get("polarity")) == ("F", "ON CREDIT", "toward F"), v
    root = {"claim": "sqrt(a) > 1.41", "rows": [
        {"name": "a", "means": "the side", "status": "verified", "ground": "m1", "value": "2"}]}
    r = zfl.run(root)
    assert r["ok"] and r["report"]["numeric"]["disposition"] == "EARNED", r
    r = zfl.run(dict(root, claim="sqrt(a) > 1.42"))
    assert r["report"]["numeric"]["disposition"] == "REFUTED", r
    print("   a number claim's receipt says T/F, its disposition and grade, and on")
    print("   credit its side; sqrt(a) > 1.41 is read, EARNED, and > 1.42 REFUTED.")

def sec8_the_credit_that_cannot_be_redeemed():
    """The judge and the passport stop contradicting each other.

    Found 2026-08-28 marking up Protagoras v. Euathlus: one report said
    `until-verification` ("go and check") about the very name the passport
    called a PERMANENT refusal ("there is nothing to check, ever"). Three
    invariants here — the mark appears where the ring is dead, it does NOT
    appear on an ordinary unverified atom, and the verdict itself is
    untouched (the core computed it correctly; only what the marking could
    not say is added beside it)."""
    print("\n### 8. a credit that cannot be redeemed says so")

    liar = {"claim": "L", "rows": [
        {"name": "L", "means": "this sentence is false",
         "status": "defined", "ground": "~Tr(L)"}]}
    j = zfl.run(liar)["report"]["judge"]
    assert j["credit"] == "UNREDEEMABLE", j
    assert j["unredeemable"] == ["L"], j
    assert j["grade"] == "until-verification", j      # the grade is NOT rewritten
    assert j["verdict"] == "Z", j                     # nor the verdict
    print("   the liar: grade untouched, credit marked UNREDEEMABLE")

    # An ordinary unverified atom is a real credit — it must NOT be marked.
    plain = {"claim": "p", "rows": [
        {"name": "p", "means": "the cat lives next door",
         "status": "unverified", "ground": ""}]}
    j2 = zfl.run(plain)["report"]["judge"]
    assert "credit" not in j2, j2
    print("   an ordinary mark is left alone — no false positive")

    # A grounded definition is completable: no mark either.
    grounded = {"claim": "g", "rows": [
        {"name": "seen", "means": "checked", "status": "verified",
         "ground": "logbook"},
        {"name": "g", "means": "g is what was seen",
         "status": "defined", "ground": "Tr(seen)"}]}
    j3 = zfl.run(grounded)["report"].get("judge") or {}
    assert "credit" not in j3, j3
    print("   a grounded definition is completable — no mark")


def sec9_the_world_has_a_clock_too():
    """The epoch floor: a conclusion resting on a clocked ground loses it.

    Every other column speaks of what is KNOWN; `expires_on` speaks of what
    stops being true. ZTL has carried the distinction since E25 and proves
    it in `EpochBoundary.lean`, but the table could not say it, so a
    temporal case had to be staged by hand in Python (Protagoras v.
    Euathlus, 2026-08-28). Three invariants: the crossing is computed, it
    is computed THROUGH the definitions, and a document with no clock is
    left exactly as it was."""
    print("\n### 9. the world has a clock, and the table can say so")

    car = {"claim": "deal_ok", "rows": [
        {"name": "registry_recheck", "means": "the pledge registry is re-read",
         "status": "unverified", "ground": ""},
        {"name": "pledge_free", "means": "not pledged", "status": "verified",
         "ground": "registry_extract", "expires_on": "registry_recheck"},
        {"name": "papers_ok", "means": "papers in order", "status": "verified",
         "ground": "vehicle_title"},
        {"name": "deal_ok", "means": "the deal may close", "status": "defined",
         "ground": "Tr(pledge_free) & Tr(papers_ok)"}]}
    e = zfl.run(car)["report"]["epoch"][0]
    assert e["event"] == "registry_recheck" and e["expires"] == ["pledge_free"]
    assert e["before"] == {"verdict": "T", "grade": "hereditary"}, e
    assert e["after"]["verdict"] == "Z", e
    assert e["survives"] is False, e
    print("   the purchased car: T/hereditary before, Z after — did NOT survive")

    # THROUGH the definitions: `deal_ok` is a defined row, and reading the
    # marking alone would have shown Z on both sides and called it survival.
    assert e["before"]["verdict"] != e["after"]["verdict"]
    print("   and it is read through the definition, not around it")

    # An event nobody declared cannot be staged.
    bad = {"claim": "a", "rows": [
        {"name": "a", "means": "x", "status": "verified", "ground": "doc",
         "expires_on": "nowhere"}]}
    codes = {i["code"] for i in zfl.run(bad)["issues"]}
    assert "E_UNKNOWN_NAME" in codes, codes
    # Only ground can expire — a mark has nothing for the clock to take.
    bad2 = {"claim": "a", "rows": [
        {"name": "ev", "means": "e", "status": "unverified", "ground": ""},
        {"name": "a", "means": "x", "status": "unverified", "ground": "",
         "expires_on": "ev"}]}
    codes2 = {i["code"] for i in zfl.run(bad2)["issues"]}
    assert "E_EXPIRY_NO_GROUND" in codes2, codes2
    print("   an undeclared event and an expiring mark are both refused")

    # A document with no clock is untouched: no floor, no key.
    plain = {"claim": "a", "rows": [
        {"name": "a", "means": "x", "status": "verified", "ground": "doc"}]}
    r = zfl.run(plain)
    assert r["applies"]["epoch"] is False and "epoch" not in r["report"]
    print("   a document with no clock is left exactly as it was")


def sec10_what_the_ground_holds_and_what_to_check():
    """After the verdict, the report says what each ground holds and how it
    came out, and — for a claim still resting on unverified inputs — which
    of them to check, by GUARANTEE and by POSSIBILITY (2026-09-24)."""
    print("\n### 10. What the ground holds, and what to check")
    yablo = {"rows": [
        {"name": "s0", "means": "none after is true", "status": "defined", "ground": "~Tr(s1) & ~Tr(s2)"},
        {"name": "s1", "means": "none after is true", "status": "defined", "ground": "~Tr(s2)"},
        {"name": "s2", "means": "none after is true", "status": "verified", "ground": "story"}]}
    rows = zfl.run(yablo)["report"]["passport_rows"]
    assert {n: (v["kind"], v["value"]) for n, v in rows.items()} == {
        "s0": ("GROUNDED", "F"), "s1": ("GROUNDED", "F"), "s2": ("GROUNDED", "T")}, rows
    assert rows["s0"]["reads"] == ["s1", "s2"] and rows["s2"]["reads"] == [], rows
    liar = {"rows": [{"name": "L", "means": "this is false", "status": "defined", "ground": "~Tr(L)"}]}
    assert zfl.run(liar)["report"]["passport_rows"]["L"] == {"kind": "PARADOX", "value": "Z", "reads": ["L"]}

    def unverified(claim, *names):
        return {"claim": claim, "rows": [{"name": n, "means": n, "status": "unverified"} for n in names]}
    rep = zfl.run(unverified("p | ~p", "p"))["report"]
    w = rep["what_to_check"]
    assert w["EARNED"]["guaranteed"] == [["p"]], w
    assert w["REFUTED"]["no_possible_set"] is True, w
    assert rep["judge"]["why"], rep["judge"]
    # IF STABLE says "classical" first (2026-12-22, the curator): true in ZTL is EARNED alone
    assert rep["judge"]["disposition"] == "EARNED IF STABLE", rep["judge"]
    assert rep["judge"]["why"].startswith("true in CLASSICAL logic, NOT earned in ZTL while ['p']"), rep["judge"]["why"]
    no = zfl.run(unverified("p & ~p", "p"))["report"]["judge"]
    assert no["disposition"] == "REFUTED IF STABLE" and no["why"].startswith("false in CLASSICAL logic, NOT refuted in ZTL"), no
    w = zfl.run(unverified("p & (q | r)", "p", "q", "r"))["report"]["what_to_check"]
    assert w["EARNED"]["possible"] == [["p", "q"], ["p", "r"]] and w["EARNED"]["no_guaranteed_set"], w
    w = zfl.run(unverified("a & b & c & d & e & f & g", *"abcdefg"))["report"]["what_to_check"]
    # read-once (ZTL 610984c): no cap — the one set that settles it is all seven
    assert w["SETTLED"]["guaranteed"] == [list("abcdefg")], w
    assert w["EARNED"]["no_guaranteed_set"] and w["EARNED"]["possible"] == [list("abcdefg")], w
    w = zfl.run(unverified("(a & b) | (a & c) | (d & e)", *"abcde"))["report"]["what_to_check"]
    assert "refused" not in w and w["SETTLED"]["guaranteed"], w     # a repeats: worlds (ZTL 6df2b38)
    many = " & ".join(f"(r{i} | r{i})" for i in range(8))           # eight repeated inputs
    w = zfl.run(unverified(many, *[f"r{i}" for i in range(8)]))["report"]["what_to_check"]
    assert "refused" in w and "up to 3" in w["refused"], w          # past REPEAT_CAP the cap stands
    settle = {"claim": "signed & delivered", "rows": [
        {"name": "signed", "means": "signed", "status": "verified", "ground": "scan-12"},
        {"name": "delivered", "means": "arrived", "status": "unverified"}]}
    w = zfl.run(settle)["report"]["what_to_check"]
    assert w["SETTLED"]["guaranteed"] == [["delivered"]], w      # one check closes it, either way
    assert w["EARNED"]["no_guaranteed_set"] and w["EARNED"]["possible"] == [["delivered"]], w
    done = {"claim": "p", "rows": [{"name": "p", "means": "p", "status": "verified", "ground": "doc"}]}
    assert "what_to_check" not in zfl.run(done)["report"]
    print("   every defined row reports its kind, value and what it reads;")
    print("   a claim on unverified inputs reports what to check, by guarantee")
    print("   and by possibility, says so when no set will do; read-once claims have")
    print("   no cap (seven inputs answered), repeated inputs too up to six of them.")


def sec11_a_public_service_cannot_be_made_to_raise_or_to_stall():
    """Found by probing the public API (2026-09-24): a value past float range
    made run() raise from the ledger branch (the service answered 500), and a
    long product chain took seconds, the readers being quadratic in length."""
    import time
    print("\n### 11. A public service cannot be made to raise or to stall")
    big = {"claim": "*".join(["a"] * 200) + " > b", "rows": [
        {"name": "a", "means": "a", "status": "verified", "ground": "doc", "value": "1" + "0" * 1000},
        {"name": "b", "means": "b", "status": "verified", "ground": "doc", "value": "1"}]}
    r = zfl.run(big)                       # raised OverflowError until this date
    assert r["ok"] is False and any(i["code"] == "E_UNREADABLE" for i in r["issues"]), r
    rows = [{"name": "a", "means": "a", "status": "verified", "ground": "doc", "value": "2"},
            {"name": "b", "means": "b", "status": "verified", "ground": "doc", "value": "1"}]
    long_claim = "*".join(["a"] * 2500) + " > b"
    codes = [(i["code"], i["where"]) for i in zfl.run({"claim": long_claim, "rows": rows})["issues"]]
    assert ("E_TOOLONG", "claim") in codes, codes
    long_ground = [{"name": "s", "means": "s", "status": "defined", "ground": " & ".join(["~Tr(s)"] * 800)}]
    codes = [(i["code"], i["where"]) for i in zfl.run({"rows": long_ground})["issues"]]
    assert ("E_TOOLONG", "row 1") in codes, codes
    near = "*".join(["a"] * 995) + " > b"             # just under the cap (2000 since 2026-09-27)
    t0 = time.process_time()
    r = zfl.run({"claim": near, "rows": rows})
    assert "E_TOOLONG" not in [i["code"] for i in r.get("issues", [])] and time.process_time() - t0 < 2.0, r
    # the same claim with `a` left WITHOUT a value: the value check parses the
    # claim once more before refusing it. MEASURED 2026-09-24: the refusal
    # went from 0.25 s to 0.50 s under load 16; a valid claim pays nothing.
    t0 = time.process_time()
    r = zfl.run({"claim": near, "rows": [dict(rows[0], value=""), rows[1]]})
    assert r["ok"] is False and time.process_time() - t0 < 2.0, (time.process_time() - t0, r["issues"])
    print("   a value past float range is an issue, not a traceback; a formula")
    print("   over 2000 characters is refused by name; one under it reads fast.")



def sec12_a_bound_over_the_whole_box_by_certificate():
    """The kernel checks, the studio searches (2026-10-09: ZTL's kernel takes no budget).
    The power into a load peaks INSIDE its range; corners and interval readings miss it."""
    print("\n12. A BOUND OVER THE WHOLE BOX, BY CERTIFICATE")
    import time
    import zflcert
    R = lambda n, v: {"name": n, "value": v, "status": "unverified", "means": n}
    rows = [R("V", "5"), R("Rs", "[10.89,11.11]"), R("RL", "[1,100]"), R("I", "?"), R("VL", "?")]
    laws = ["V - VL = I*Rs", "VL = I*RL"]

    def cert(*cs):
        r = zfl.run({"rows": rows, "claim": "", "bounds": list(cs)})
        assert r["ok"], r["issues"]
        return r["report"]["bounds"]

    c = cert({"bound": "VL*I <= 0.6", "laws": laws})[0]
    assert c["verdict"] == "CHECKED" and "solved the linear laws itself" in c["checked_by"], c
    print(f"   VL*I <= 0.6 (the peak 0.5739 is inside): CHECKED, {c['pieces']} pieces, {c['found_by']}")
    c = cert({"bound": "VL*I <= 0.57", "laws": laws})[0]
    assert c["verdict"] == "FAILS" and zflcert.Fraction(c["value_there"]) > zflcert.Fraction(57, 100), c
    print(f"   VL*I <= 0.57: FAILS at {c['at']} — {c['value_there']} exactly")
    c = cert({"bound": "V*V*RL/((Rs + RL)*(Rs + RL)) <= 0.6"})[0]
    tree = c.get("tree") or zflcert._search(*_expr_for("V*V*RL/((Rs + RL)*(Rs + RL))", rows), "<=",
                                            zflcert.Fraction(3, 5), [0])["tree"]
    c = cert({"bound": "V*V*RL/((Rs + RL)*(Rs + RL)) <= 0.6", "tree": tree})[0]
    assert c["verdict"] == "CHECKED" and c["found_by"] == "brought with the document", c
    bad = {"leaf": "monotone", "signs": {"RL": "+", "Rs": "-"}}
    c = cert({"bound": "V*V*RL/((Rs + RL)*(Rs + RL)) <= 0.6", "tree": bad})[0]
    assert c["verdict"] == "REFUSED" and "kernel rejected" in c["reason"], c
    print("   a brought tree: CHECKED as brought; a false one (RL increasing everywhere): REFUSED by the kernel")
    rows2 = [R("V", "5"), R("Rs", "10/3"), R("RL", "[1,100]")]
    r = zfl.run({"rows": rows2, "claim": "", "bounds": {"bound": "V*V*RL/((Rs + RL)*(Rs + RL)) <= 15/8"}})
    c = r["report"]["bounds"][0]
    assert c["verdict"] == "NOT FOUND" and "nothing is claimed" in c["reason"], c
    print("   the bound exactly AT the peak (15/8 at RL = 10/3): NOT FOUND — nothing claimed either way")
    for junk, word in (({"bound": "VL*I < 0.6"}, "REFUSED"), ({"bound": "VL*I <= x"}, "REFUSED"),
                       ({"bound": "VL*I <= 0.6"}, "REFUSED"),
                       ({"bound": "VL*I <= 0.6", "laws": ["V - VL = I*Rs"]}, "REFUSED"),
                       ({"bound": "VL*I <= 0.6", "laws": [1, 2]}, "REFUSED"),
                       ({"bound": "RL <= 1000", "tree": "x"}, "REFUSED"),
                       ({"bound": "VL*I <= 0.6", "laws": ["VL*I = 1", "VL = I*RL"]}, "REFUSED")):
        c = cert(junk)[0]
        assert c["verdict"] == word, (junk, c)
    big = {"split": "RL", "at": "2", "lo": {"leaf": "interval"}, "hi": {"leaf": "interval"}}
    for _ in range(16):
        big = {"split": "RL", "at": "2", "lo": big, "hi": big}
    c = cert({"bound": "RL <= 1000", "tree": big})[0]
    assert c["verdict"] == "REFUSED" and "nodes" in c["reason"], c
    r = zfl.run({"rows": [R("x", "[0,inf]")], "claim": "", "bounds": {"bound": "x <= 1"}})
    assert r["report"]["bounds"][0]["verdict"] == "REFUSED"
    print("   seven malformed certificates, an oversized tree, an infinite box: each REFUSED aloud, none raised")
    names = "abcd"
    rows3 = [R(n, "[1,2]") for n in names]
    worst = 0.0
    for k in (29, 32, 60, 200):
        x = "*".join(f"({names[i % 4]}-{1 + (i % 97) / 100:.2f})" for i in range(k))[:1990]
        t = time.process_time()
        zfl.run({"rows": rows3, "claim": "", "bounds": [{"bound": x + " <= 1/1000000"}] * 4})
        worst = max(worst, time.process_time() - t)
    # CPU time, not wall time, and a bound that tells a stall from a busy machine (2026-12-02). MEASURED: this loop's
    # worst document 1.78 s wall alone; under run_all (30 stands at once, beside a training run) 12.2 s wall and 5.8 s
    # CPU. The stall this guards against held a worker for minutes. 2026-12-04, MEASURED on GitHub's runner (the
    # regression workflow): 10.0 s and 10.2 s CPU on two runs, both over the 8 s set on 12-02 — the runner's CPU is
    # slower than ours, not the code (the commits changed only Lean). 30 s CPU still catches a minutes-long stall.
    assert worst < 30, worst
    print(f"   a public service: the worst probed document (products up to 200 factors, 4 certificates "
          f"asked, {zfl.MAX_CERTIFICATES} read) took {worst:.2f} s")


def _expr_for(text, rows):
    import zflcert
    q, _ = zflcert.parse_quantities(zfl.to_sheet(rows))
    e = zflcert._parse_arith(text, q)
    names = sorted(n for n in zflcert.ZC._names(e) if q[n]["lo"] < q[n]["hi"])
    return e, q, names


def sec11b_the_cap_counts_repeated_atoms():
    """2026-09-29, the curator: fix the studio's cap. The exact guarantee branches
    only on atoms named more than once (zverify._only, 27.09); E57 puts the hardness
    exactly there. So repeated atoms are capped at 10, all atoms at 64."""
    import random
    import time
    print("\n### 11b. The cap counts REPEATED atoms, not all of them")
    def rows(names, seed=1):
        rnd = random.Random(seed); out = []
        for n in names:
            s = rnd.choice(["verified", "unverified"])
            out.append({"name": n, "means": n, "status": s, **({"ground": "doc"} if s == "verified" else {})})
        return out
    def codes(doc):
        return [i["code"] for i in zfl.validate(doc)]
    once = [f"a{i}" for i in range(40)]
    ops = ["&", "|", "->", "^", "<->"]
    claim = once[0]
    for k, x in enumerate(once[1:]):
        claim = f"({claim} {ops[k % 5]} {x})"
    t0 = time.process_time()
    r = zfl.run({"claim": claim, "rows": rows(once)})
    assert r["ok"] and time.process_time() - t0 < 1.0, (r.get("issues"), time.process_time() - t0)
    # a read-once formula of 40 atoms is judged, not refused (refused before today)
    twice = [f"b{i}" for i in range(11)]
    rep = " & ".join(f"({x} | ~{x})" for x in twice)
    assert "E_TOOBIG" not in codes({"claim": rep, "rows": rows(twice)})      # 11 repeated, meeting nowhere (2026-11-30: the form)
    assert "E_TOOBIG" not in codes({"claim": "(" + " ^ ".join(twice) + ") <-> (" + " ^ ".join(reversed(twice)) + ")",
                                    "rows": rows(twice)})                   # meeting at the root: admitted since 30.11 (the judge searches)
    assert "E_TOOBIG" not in codes({"claim": " & ".join(f"({x} | ~{x})" for x in twice[:10]),
                                    "rows": rows(twice[:10])})              # 10 repeated
    # repeated ACROSS formulas counts too: once in the claim, once in a defined row
    split = {"claim": " & ".join(twice) + " & d",
             "rows": rows(twice) + [{"name": "d", "means": "d", "status": "defined", "ground": " | ".join(twice)}]}
    assert "E_TOOBIG" not in codes(split), codes(split)       # 2026-11-30: repeated atoms are no longer refused
    many = [f"c{i}" for i in range(65)]
    assert "E_TOOBIG" in codes({"claim": " & ".join(many), "rows": rows(many)})   # 65 distinct
    # the hardest honest case that fits the length cap — MEASURED 0.66 s
    m = 5
    V = lambda p, h: f"x{p}_{h}"
    atoms = [V(p, h) for p in range(m + 1) for h in range(m)]
    cl = ["(" + " | ".join(V(p, h) for h in range(m)) + ")" for p in range(m + 1)]
    cl += [f"(~{V(p, h)} | ~{V(q, h)})" for h in range(m) for p in range(m + 1) for q in range(p + 1, m + 1)]
    php = f"({' & '.join(f'({x} | ~{x})' for x in atoms)}) -> ~({' & '.join(cl)})"
    c = codes({"claim": php, "rows": [{"name": x, "means": x, "status": "unverified"} for x in atoms]})
    assert "E_TOOBIG" in c or "E_TOOLONG" in c, c      # 30 repeated atoms: refused, not judged
    print("   40 atoms named once: judged; 11 named twice: refused; 10: judged;")
    print("   a repeat across claim and defined row counts; 65 distinct: refused.")

def sec20_a_system_of_equations_is_a_question_too():
    """(2026-11-08, the curator's "Синтаксис систем в ZFL — принято. Делай."; answer A first) Several unknowns `x=?`
    and a claim made of as many equations is a SYSTEM: zsystem proves a solution in a cube, the only one there
    (Krawczyk, the contraction form, checked exactly with the kernel's readings); the answer says that solutions
    outside the cube are not excluded (W_SYSTEM_LOCAL). Both sides: a nonlinear system is solved (and the solution
    satisfies the equations, checked in floats, a route the kernel does not take); a parameter on credit makes the
    answer ON CREDIT; a system with no real solution is not "solved"; a claim with an inequality is not a system;
    a linear system keeps the exact solver. Forgeries of the certificate are refused."""
    import math
    import zsystem
    from fractions import Fraction
    print("-" * 72)
    print("§20 a system of equations is a question too")
    U = lambda n: {"name": n, "means": n, "status": "unverified", "value": "?"}
    r = zfl.run({"rows": [U("x"), U("y")], "claim": "x*x + y*y = 1 & x = exp(y)"})
    n = r["report"]["numeric"]
    assert r["ok"] and n["disposition"] == "EARNED" and n["verdict"] == "T", n
    assert any(i["code"] == "W_SYSTEM_LOCAL" for i in r["issues"]), r["issues"]
    x = float(Fraction(n["solved"]["x"]["lo"]) + Fraction(n["solved"]["x"]["hi"])) / 2
    y = float(Fraction(n["solved"]["y"]["lo"]) + Fraction(n["solved"]["y"]["hi"])) / 2
    assert abs(x * x + y * y - 1) < 1e-5 and abs(x - math.exp(y)) < 1e-5, (x, y)
    print(f"   x*x + y*y = 1 & x = exp(y): EARNED, a solution near ({x:.6f}, {y:.6f}), unique in its cube")
    rows = [U("x"), U("y"), U("z"), {"name": "a", "means": "a", "status": "unverified", "value": "[1.99,2.01]"},
            {"name": "b", "means": "b", "status": "unverified", "value": "[0.49,0.51]"}]
    r = zfl.run({"rows": rows, "claim": "x + y + z = 3 & x*exp(y) = a & ln(z) + x*y = b"})
    n = r["report"]["numeric"]
    assert n["disposition"] == "ON CREDIT" and n["verdict"] == "T" and set(n["solved"]) == {"x", "y", "z"}, n
    print("   3×3 with parameters on credit: ON CREDIT, a solution for every parameter in the box")
    r = zfl.run({"rows": [U("x"), U("y")], "claim": "x*x + y*y = -1 & x = y"})
    assert not r["report"]["numeric"]["solved"] and r["report"]["numeric"]["verdict"] != "T"
    assert not any(i["code"] == "W_SYSTEM_LOCAL" for i in r["issues"])
    r = zfl.run({"rows": [U("x"), U("y")], "claim": "x*x + y*y <= 1 & x = exp(y)"})
    assert not any(i["code"] == "W_SYSTEM_LOCAL" for i in r["issues"])
    r = zfl.run({"rows": [U("x"), U("y")], "claim": "x + y = 3 & x - y = 1"})
    n = r["report"]["numeric"]
    assert n["solved"]["x"]["pinned"] and n["solved"]["x"]["lo"] == "2", n
    r = zfl.run({"rows": [U("s"), U("area")], "claim": "area == s*s & area - 5*s + 6 == 0"})
    n = r["report"]["numeric"]
    assert n["solved"]["s"].get("roots") == ["2", "3"] and not n["solved"]["s"].get("system"), n
    print("   no real solution: not solved; an inequality: not a system; a linear system and paired exact roots:")
    print("   the exact solver's answer stays (it is complete; the system's is local)")
    # forgeries of the certificate
    import znumjudge as ZJ
    qs = ZJ.parse_quantities("x=? credit, y=? credit")[0]
    laws = [ZJ._parse_arith("(x*x + y*y) - (1)", qs), ZJ._parse_arith("(x) - (exp(y))", qs)]
    cert, res = zsystem.search(laws, ["x", "y"], qs)
    assert res[0]
    far = dict(cert, centre=[str(Fraction(c) + Fraction(1, 64)) for c in cert["centre"]])
    assert not zsystem.check(laws, ["x", "y"], qs, far)[0]
    wide = dict(cert, radius="1")
    assert not zsystem.check(laws, ["x", "y"], qs, wide)[0]
    flat = dict(cert, Z=[["0", "0"], ["0", "0"]])
    assert not zsystem.check(laws, ["x", "y"], qs, flat)[0]
    print("   forged certificates refused: the cube moved off the solution, a radius 1 (no contraction), Z = 0")


def sec21_a_system_in_a_search_region_is_answered_completely():
    """(2026-11-08, the curator's "Делай Б") Every unknown with a search region `x = ? in [a, b]`: the region is
    exhausted (each box excluded by the kernel's readings or inside a certified solution's cube) and the answer is
    COMPLETE (W_SYSTEM_ALL). Both sides: the circle meets the exponential twice in [-2, 2]² — both found, each checked
    against the equations in floats; x² + y² = −1 has none — REFUTED; without regions the answer stays local
    (W_SYSTEM_LOCAL); a region beside an exact answer to a system is said to be unused (W_REGION_UNUSED); a malformed region is
    an error at the cell (E_VALUE_FORM). Sabotage: with the exclusion switched off the region is never exhausted —
    no complete answer is claimed."""
    import math
    import zsystem
    from fractions import Fraction
    print("-" * 72)
    print("§21 a system in a search region is answered completely")
    U = lambda n, v="?": {"name": n, "means": n, "status": "unverified", "value": v}
    r = zfl.run({"rows": [U("x", "? in [-2, 2]"), U("y", "? in [-2, 2]")], "claim": "x*x + y*y = 1 & x = exp(y)"})
    n = r["report"]["numeric"]
    assert n["disposition"] == "EARNED" and n["system"]["complete"] and n["system"]["solutions"] == 2, n
    assert any(i["code"] == "W_SYSTEM_ALL" for i in r["issues"])
    pts = []
    for bx, by in zip(n["solved"]["x"]["roots"], n["solved"]["y"]["roots"]):
        x = float(sum(Fraction(t) for t in bx.strip("[]").split(","))) / 2
        y = float(sum(Fraction(t) for t in by.strip("[]").split(","))) / 2
        assert abs(x * x + y * y - 1) < 1e-5 and abs(x - math.exp(y)) < 1e-5, (x, y)
        pts.append((round(x, 6), round(y, 6)))
    print(f"   the circle meets the exponential in [-2,2]²: ALL the solutions, {sorted(pts)}")
    r = zfl.run({"rows": [U("x", "? in [-2, 2]"), U("y", "? in [-2, 2]")], "claim": "x*x + y*y = -1 & x = y"})
    assert r["report"]["numeric"]["disposition"] == "REFUTED" and r["report"]["numeric"]["verdict"] == "F"
    r = zfl.run({"rows": [U("x"), U("y")], "claim": "x*x + y*y = 1 & x = exp(y)"})
    assert any(i["code"] == "W_SYSTEM_LOCAL" for i in r["issues"]) and not r["report"]["numeric"]["system"]["complete"]
    r = zfl.run({"rows": [U("x", "? in [-5, 5]"), U("y", "? in [-5, 5]")], "claim": "x + y = 3 & x - y = 1"})
    assert any(i["code"] == "W_REGION_UNUSED" for i in r["issues"])   # the exact solver answered the system itself
    r = zfl.run({"rows": [U("x", "? in [a, b]")], "claim": "x*x = 2"})
    assert not r["ok"] and any(i["code"] == "E_VALUE_FORM" for i in r["issues"])
    print("   none in the region: REFUTED; no regions: local; an exact answer to a system: unused, said; "
          "a malformed region: refused")
    import znumjudge as ZJ
    qs = ZJ.parse_quantities("x=? credit, y=? credit")[0]
    laws = [ZJ._parse_arith("(x*x + y*y) - (1)", qs), ZJ._parse_arith("(x) - (exp(y))", qs)]
    keep = zsystem._excluded
    zsystem._excluded = lambda laws, qs, box: False
    try:
        res = zsystem.solve_all(laws, ["x", "y"], qs, {"x": (Fraction(-2), Fraction(2)), "y": (Fraction(-2), Fraction(2))},
                                budget=400)
    finally:
        zsystem._excluded = keep
    assert not res["complete"], res
    print("   sabotage: with the exclusion off the region is never exhausted — no complete answer")


def sec26_the_cheapest_order_of_checks():
    """(2026-11-27) The cost of checking in the language: a row's `check_cost`, and the report's `check_plan` (zplan.py;
    the optimum is lean/ZPlan.lean). Both sides: a document with no cost gets no section and keeps the rest of its
    report to the letter; with costs the plan is the judge's own, re-walked here; a missing cost, a bad one, a cost on
    a defined row and too many statements are refusals; a chance row is never asked; with equal costs the cheapest set
    is one of the reverse pass's own guaranteed sets; two sabotages are seen."""
    print("-" * 72)
    print("§26 the cheapest order of checks: a row's cost of checking")
    import copy
    import zplan
    U = lambda n, c="", **k: dict({"name": n, "status": "unverified", "ground": "", "means": n, "check_cost": c}, **k)
    C = "(a & b) | (~a & c)"
    def rep(doc):
        r = zfl.run(doc)
        assert r["ok"], r.get("issues")
        return r["report"]
    # no cost -> no section; and the rest of the report is what it was without the column
    plain = rep({"rows": [U("a"), U("b"), U("c")], "claim": C})
    assert "check_plan" not in plain
    priced = rep({"rows": [U("a", "1"), U("b", "5"), U("c", "2")], "claim": C})
    rest = copy.deepcopy(priced); cp = rest.pop("check_plan")
    assert rest == plain, "a cost of checking moved something besides its own section"
    # the plan: a first (cost 1), then b or c; the dearest branch is a + b = 6; the set way costs 8
    assert cp["worst_case"]["cost"] == "6" and cp["worst_case"]["plan"]["check"] == "a" and cp["cheapest_set"]["cost"] == "8", cp
    assert cp["best_case"]["EARNED"] == {"cost": "3", "if": [["a", "F"], ["c", "T"]]}, cp["best_case"]
    assert "check a (cost 1)" in cp["worst_case"]["read_as"] and "lean/ZPlan.lean" in cp["proved"]
    ck = zplan.check(C, {x: "Z" for x in "abc"}, {"a": 1, "b": 5, "c": 2}, cp["worst_case"]["plan"])
    assert ck == {"ok": True, "worst": "6", "why": None}, ck
    # the cost as a JSON number, and a fraction
    cp2 = rep({"rows": [U("a", 1), U("b", "1/2")], "claim": "a & b"})["check_plan"]
    assert cp2["worst_case"]["cost"] == "3/2" and cp2["worst_case"]["plan"]["check"] == "b", cp2
    # a verified row keeps its cost and is not asked; the plan is over the unverified ones
    V = dict(U("a", "100"), status="verified", ground="doc")
    cp3 = rep({"rows": [V, U("b", "5"), U("c", "2")], "claim": C})["check_plan"]
    # (a = T: the claim is now b; c is still unverified but no branch needs it - the plan asks b alone)
    assert cp3["dirty"] == ["b", "c"] and cp3["worst_case"]["cost"] == "5" and cp3["worst_case"]["plan"]["check"] == "b" \
        and cp3["worst_case"]["checks_at_most"] == 1, cp3
    # REFUSALS. One cost missing: named, no guess. Bad costs, a cost on a defined row: the document is refused.
    miss = rep({"rows": [U("a", "1"), U("b"), U("c")], "claim": C})["check_plan"]
    assert miss.get("no_cost") == ["b", "c"] and "worst_case" not in miss, miss
    for bad in ("-1", "much", "1/0"):
        r = zfl.run({"rows": [U("a", bad), U("b", "1")], "claim": "a & b"})
        assert not r["ok"] and any(i["code"] == "E_CHECK_COST" for i in r["issues"]), (bad, r.get("issues"))
    r = zfl.run({"rows": [U("a", "1"), U("b", "1"), {"name": "d", "status": "defined", "ground": "a & b", "check_cost": "3"}],
                 "claim": "d"})
    assert not r["ok"] and any(i["code"] == "E_CHECK_COST" for i in r["issues"]), r.get("issues")
    many = [U(f"g{i}", "1") for i in range(zfl.CHECK_PLAN_CAP + 1)]
    big = rep({"rows": many, "claim": " | ".join(x["name"] for x in many)})["check_plan"]
    assert "refused" in big and "worst_case" not in big, big
    edge = [U(f"g{i}", "1") for i in range(zfl.CHECK_PLAN_CAP)]
    assert rep({"rows": edge, "claim": " | ".join(x["name"] for x in edge)})["check_plan"]["worst_case"]["cost"] == str(zfl.CHECK_PLAN_CAP)
    # CHANCE: a row with a degree is never asked; where the claim rests on it no plan settles the matter, and that is said
    A = {"name": "a", "status": "verified", "ground": "m", "degree": "0.3", "means": "a"}
    ch = rep({"rows": [A, U("c", "2")], "claim": "a | c"})["check_plan"]
    assert ch["held"] == ["a"] and "worst_case" not in ch and "no plan" in ch["no_plan"] \
        and ch["best_case"]["EARNED"] == {"cost": "2", "if": [["c", "T"]]}, ch
    # WITH EQUAL COSTS THE CHEAPEST SET IS ONE OF THE REVERSE PASS'S OWN GUARANTEED SETS (two routes, one answer)
    n_same = 0
    for claim in (C, "a & b", "a | b", "(a -> b) & c", "a ^ b", "(a | b) & (a | c)", "a <-> (b & c)"):
        names = sorted(zfl.names_in(claim))
        j = rep({"rows": [U(x, "1") for x in names], "claim": claim})
        fam = sorted(sorted(x) for x in j["what_to_check"]["SETTLED"]["guaranteed"])
        cs = j["check_plan"]["cheapest_set"]
        assert sorted(cs["check_together"]) in fam and int(cs["cost"]) == min(len(x) for x in fam), (claim, cs, fam)
        assert int(j["check_plan"]["worst_case"]["cost"]) <= int(cs["cost"]), claim
        n_same += 1
    # SABOTAGE 1: the wiring loses `hold` - the chance row gets asked
    real_plan = zplan.plan
    zplan.plan = lambda claim, m, costs, hold=(), cap=10: real_plan(claim, m, dict(costs, a=1), hold=(), cap=cap)
    try:
        bad = rep({"rows": [A, U("c", "2")], "claim": "a | c"})["check_plan"]
        assert bad.get("held") != ["a"] and "worst_case" in bad
    finally:
        zplan.plan = real_plan
    # SABOTAGE 2: the better branch taken for the worse - the price claimed is not the plan's own worst cost
    zplan.MUTANT["best_branch"] = True
    try:
        mut = rep({"rows": [U("a", "1"), U("b", "5")], "claim": "a | b"})["check_plan"]["worst_case"]
    finally:
        zplan.MUTANT.clear()
    assert mut["cost"] == "1" and zplan.check("a | b", {"a": "Z", "b": "Z"}, {"a": 1, "b": 5}, mut["plan"])["worst"] == "6"
    assert rep({"rows": [U("a", "1"), U("b", "5")], "claim": "a | b"})["check_plan"]["worst_case"]["cost"] == "6"
    print("   no cost -> no section, the rest of the report untouched; with costs: a first, 6 in the worst case (the set: 8)")
    print("   a missing cost named, bad costs and a cost on a defined row refused, beyond the cap refused; a chance row")
    print(f"   never asked; equal costs: the cheapest set is the reverse pass's own on {n_same} claims; two sabotages seen")


def sec27_a_quantum_question_is_said_not_dropped():
    """(2026-11-28) A row carrying `observable` or `subspace` is a valid ZFL row that the kernel does not read as a
    question: it says so (W_QZ_FIELD), judges as before, and stays silent where no such field stands."""
    print("-" * 72)
    print("§27 a quantum question on a row: said, not dropped in silence")
    base = [{"name": "up", "status": "verified", "ground": "run-1", "means": "up"},
            {"name": "x1", "status": "unverified", "means": "x1"}]
    plain = zfl.run({"rows": base, "claim": "up | x1"})
    for field, val in (("observable", "Z"), ("subspace", "1 0")):
        rows = [dict(base[0], **{field: val}), base[1]]
        r = zfl.run({"rows": rows, "claim": "up | x1"})
        hits = [i for i in r["issues"] if i["code"] == "W_QZ_FIELD"]
        assert r["ok"] and len(hits) == 1 and hits[0]["level"] == "warn", r["issues"]
        assert r["report"]["judge"]["disposition"] == plain["report"]["judge"]["disposition"]
    assert plain["ok"] and not [i for i in plain["issues"] if i["code"] == "W_QZ_FIELD"]
    assert not [i for i in zfl.run({"rows": [dict(base[0], observable="  "), base[1]], "claim": "up"})["issues"] if i["code"] == "W_QZ_FIELD"]
    print("   observable / subspace: one warning each, the verdict as without the field; no field or a blank one: silent")


def sec28_a_field_that_is_not_read_is_said():
    """(2026-11-28) `coerce` carries an allow-list of the document's fields and drops the rest. Until today in
    silence: now each dropped field is NAMED (W_UNREAD_FIELD), the verdict is as without it, a field the kernel
    reads is never named, and running the door twice changes nothing."""
    print("-" * 72)
    print("§28 a field of the document that the kernel does not read: said, not dropped in silence")
    rows = [{"name": "up", "status": "verified", "ground": "run-1", "means": "up"},
            {"name": "x1", "status": "unverified", "means": "x1"}]
    plain = zfl.run({"rows": rows, "claim": "up | x1"})
    un = lambda r: [i for i in r["issues"] if i["code"] == "W_UNREAD_FIELD"]
    assert plain["ok"] and not un(plain)
    r = zfl.run({"rows": rows, "claim": "up | x1", "functional": "up - 1/2 x1"})
    assert r["ok"] and len(un(r)) == 1 and un(r)[0]["level"] == "warn" and un(r)[0]["where"] == "document / functional", r["issues"]
    assert "QZ judge" in un(r)[0]["hint"] and r["report"]["judge"]["disposition"] == plain["report"]["judge"]["disposition"]
    r = zfl.run({"rows": rows, "claim": "up | x1", "gruonds": "run-1", "note": 7})          # a misspelt field, and a stranger
    assert r["ok"] and sorted(i["where"] for i in un(r)) == ["document / gruonds", "document / note"], r["issues"]
    assert all("it reads: rows, claim, grounds" in i["hint"] for i in un(r))
    full = {"rows": rows, "claim": "up | x1", "grounds": "run-1", "ask": [], "need": "0.5", "independent": False, "sets": ""}
    assert not un(zfl.run(full)), "a field the kernel reads is never named"
    twice = zfl.coerce(zfl.coerce({"rows": rows, "claim": "up", "functional": "up"}))        # the door, passed twice
    assert twice["_unread"] == ["functional"] and len(un({"issues": zfl.validate(twice)})) == 1
    assert len(un({"issues": zfl.validate({"rows": rows, "claim": "up", "x" * 500: 1})})[0]["where"]) < 80, "a long name is cut"
    print("   functional (the QZ judge's), a misspelt name, a stranger: one warning each, the verdict unchanged; known fields: silent")


def sec29_a_wrong_type_at_the_door_is_refused_not_raised():
    """(2026-11-29) Fuzzing of the QZ judge, reproduced with zfl.run alone: `"rows": 1.5` raised TypeError in coerce, and
    `true` in a cell that is read as text raised AttributeError / TypeError in validate (name, means, status, ground,
    degree, value, unit, expires_on). A public judge meets input it did not write: there an exception is a 500, a
    refusal is an answer. Now: E_FORM_TYPE, addressed to the cell. What is NOT changed: a number in a cell is still
    text written without quotes; `false` and null still read as an empty cell; a flag (sample, convention) is a flag."""
    print("-" * 72)
    print("§29 a wrong TYPE at the door: a refusal with a code and a cell, never an exception")
    base = {"name": "p", "means": "m", "status": "unverified"}
    def errs(doc):
        r = zfl.run(doc)                                         # must not raise: that is the check
        return [(i["code"], i["where"]) for i in r["issues"] if i["level"] == "error"]
    for bad in (1.5, True, "abc", {"a": 1}):
        e = errs({"rows": bad, "claim": "p"})
        assert ("E_FORM_TYPE", "rows") in e, (bad, e)
    for empty in (None, 0, "", []):
        e = errs({"rows": empty, "claim": "p"})
        assert ("E_FORM_TYPE", "rows") not in e and ("E_EMPTY", "table") in e, (empty, e)
    n = 0
    for cell in sorted(zfl.TEXT_CELLS):
        row = dict(base, status="verified", ground="g") if cell not in ("status", "ground") else dict(base)
        row[cell] = True
        e = errs({"rows": [row], "claim": "p"})
        assert ("E_FORM_TYPE", f"row 1 / {cell}") in e, (cell, e)
        n += 1
        for other in (False, None, 3, 2.5, ["a"], {"a": 1}):      # whatever these give, it is not E_FORM_TYPE and not a raise
            row[cell] = other
            assert not any(c == "E_FORM_TYPE" for c, _ in errs({"rows": [row], "claim": "p"})), (cell, other)
    assert n == len(zfl.TEXT_CELLS) >= 12
    e = errs({"rows": [base, dict(base, name="q", ground=True)], "claim": "p"})
    assert e == [("E_FORM_TYPE", "row 2 / ground")], e           # addressed to the row and the cell
    r = zfl.run({"rows": [dict(base, status="verified", ground="g", sample=True, convention=True)], "claim": "p"})
    assert not any(i["code"] == "E_FORM_TYPE" for i in r["issues"]), "a flag written true is a flag"
    twice = zfl.coerce(zfl.coerce({"rows": [dict(base, ground=True)], "claim": "p"}))      # the door, passed twice
    assert [i["where"] for i in zfl.validate(twice) if i["code"] == "E_FORM_TYPE"] == ["row 1 / ground"], "the refusal survives a second pass"
    hint = [i["hint"] for i in zfl.validate({"rows": [dict(base, means=True)], "claim": "p"}) if i["code"] == "E_FORM_TYPE"][0]
    assert "true" in hint and "quotes" in hint, hint
    print(f"   rows that are not a list; true in each of the {n} text cells: E_FORM_TYPE at the cell. Numbers, false, null, flags: as before")


def sec11c_the_kernel_trees_caps():
    """Found by probing the public API (2026-09-24): a value past float range
    made run() raise from the ledger branch (the service answered 500), and a
    long product chain took seconds, the readers being quadratic in length."""
    import time
    print("\n### 11. A public service cannot be made to raise or to stall")
    # The atom cap counts what the core READS (2026-09-26). A comparison is an
    # atom (one name, fourteen comparisons cost seconds); a witness label on a
    # non-defined row is not (introspect's `san-guard-filter_var-...-L48` read
    # as five atoms refused 1 080 SARD documents).
    # (2026-09-27: comparisons are capped on their own at 16, plain atoms at 10)
    for n, capped in ((16, False), (17, True)):
        chain = {"claim": " ^ ".join(f"(x <= {j})" for j in range(1, n + 1)),
                 "rows": [{"name": "x", "means": "x", "status": "unverified", "value": "[0,50]"}]}
        got = any(i["code"] == "E_TOOBIG" for i in zfl.validate(chain))
        assert got == capped, f"{n} comparisons: capped={got}, want {capped}"
    labels = {"claim": "safe", "rows": [
        {"name": "tainted", "ground_kind": "act", "status": "verified", "ground": "src-_GET-L45", "means": "t"},
        {"name": "sanitized", "ground_kind": "act", "status": "verified",
         "ground": "san-guard-filter_var-FILTER_VALIDATE_FLOAT-L48", "means": "s"},
        {"name": "safe", "status": "defined", "ground": "~Tr(tainted) | Tr(sanitized)", "means": "c"}]}
    assert not any(i["code"] == "E_TOOBIG" for i in zfl.validate(labels)), "witness labels are not atoms"
    print("   the cap counts comparisons, not witness labels: ok")
    # 2026-09-29: plain atoms are capped by REPEATS (10), all atoms at 64. The exact
    # guarantee branches only on atoms named twice (zverify._only); E57 puts the
    # hardness there. MEASURED in ztlstudio a78db5a (40 read-once atoms < 0.01 s;
    # 30 repeated in guard -> ~PHP(6,5), 0.66 s).
    def _rows(ns):
        return [{"name": n, "means": n, "status": "unverified"} for n in ns]
    once = [f"a{i}" for i in range(40)]
    assert not any(i["code"] == "E_TOOBIG" for i in zfl.validate(
        {"claim": " & ".join(once), "rows": _rows(once)})), "40 atoms named once are not capped"
    rep = [f"b{i}" for i in range(11)]
    assert not any(i["code"] == "E_TOOBIG" for i in zfl.validate(
        {"claim": " & ".join(f"({x} | ~{x})" for x in rep[:10]), "rows": _rows(rep[:10])})), "10 repeated pass"
    # 2026-11-30: past 10 repeated the FORM decides (zreach.width, MAX_SHARED): 11 conjuncts (b | ~b) meet nowhere
    # (width 1) and pass; "xor of 11 <-> xor of 11" meets at its root (width 11) and is capped.
    assert not any(i["code"] == "E_TOOBIG" for i in zfl.validate(
        {"claim": " & ".join(f"({x} | ~{x})" for x in rep), "rows": _rows(rep)})), "11 repeated, width 1, pass"
    # 2026-11-30, later: past the form the judge SEARCHES (zcdcl, checked evidence) — no refusal on repeated atoms
    assert not any(i["code"] == "E_TOOBIG" for i in zfl.validate(
        {"claim": "(" + " ^ ".join(rep) + ") <-> (" + " ^ ".join(reversed(rep)) + ")", "rows": _rows(rep)})), \
        "11 repeated meeting at one node: admitted, the judge decides or says UNSEARCHED"
    many = [f"c{i}" for i in range(65)]
    assert any(i["code"] == "E_TOOBIG" for i in zfl.validate(
        {"claim": " & ".join(many), "rows": _rows(many)})), "65 distinct are capped"
    print("   plain atoms: repeated ones not capped (exact within the form, searched past it); 64 in all: ok")
    big = {"claim": "*".join(["a"] * 200) + " > b", "rows": [
        {"name": "a", "means": "a", "status": "verified", "ground": "doc", "value": "1" + "0" * 1000},
        {"name": "b", "means": "b", "status": "verified", "ground": "doc", "value": "1"}]}
    r = zfl.run(big)                       # raised OverflowError until this date
    assert r["ok"] is False and any(i["code"] == "E_UNREADABLE" for i in r["issues"]), r
    rows = [{"name": "a", "means": "a", "status": "verified", "ground": "doc", "value": "2"},
            {"name": "b", "means": "b", "status": "verified", "ground": "doc", "value": "1"}]
    long_claim = "*".join(["a"] * 2500) + " > b"
    codes = [(i["code"], i["where"]) for i in zfl.run({"claim": long_claim, "rows": rows})["issues"]]
    assert ("E_TOOLONG", "claim") in codes, codes
    long_ground = [{"name": "s", "means": "s", "status": "defined", "ground": " & ".join(["~Tr(s)"] * 800)}]
    codes = [(i["code"], i["where"]) for i in zfl.run({"rows": long_ground})["issues"]]
    assert ("E_TOOLONG", "row 1") in codes, codes
    near = "*".join(["a"] * 995) + " > b"             # just under the cap (2000 since 2026-09-27)
    t0 = time.process_time()
    r = zfl.run({"claim": near, "rows": rows})
    assert "E_TOOLONG" not in [i["code"] for i in r.get("issues", [])] and time.process_time() - t0 < 2.0, r
    print("   a value past float range is an issue, not a traceback; a formula")
    print("   over 2000 characters is refused by name; one under it reads fast.")


def sec30_the_reverse_pass_cannot_stall():
    """THE REVERSE PASS HAS LIMITS OF ITS OWN (2026-12-02). This 203-character claim on 24 names, six of them repeated,
    held the public studio's reverse pass for minutes since October (zbackward_tree's worlds times an exponential
    family of minimal sets); found when the two trees' zfl were merged. Now: refused at once, with the reason."""
    print("-" * 72)
    print("30. THE REVERSE PASS CANNOT BE MADE TO STALL")
    import time as _t
    claim = '(((((x17 -> (~x2 ^ x11)) -> x1) | (((~x0 & x11) <-> (x0 ^ ~x10)) ^ (x11 | (x11 -> ~x11)))) | ((x13 ^ ((x8 <-> x19) -> (~x16 -> x16))) -> ((~x20 -> (x18 -> x20)) ^ ((~x22 ^ x13) -> (x20 <-> x21))))) & x8)'
    d = {"rows": [{"name": f"x{j}", "status": "unverified"} for j in range(24)], "claim": claim}
    t0 = _t.process_time()
    r = zfl.run(d)
    dt = _t.process_time() - t0
    w = r["report"].get("what_to_check") or {}
    print(f"   {dt:.2f} s; what_to_check: {w}")
    assert dt < 2.0, dt
    assert "refused" in w and "used more than once" in w["refused"], w
    f8 = " & ".join(f"(a{i} | b{i})" for i in range(8))
    names = [f"a{i}" for i in range(8)] + [f"b{i}" for i in range(8)]
    t0 = _t.process_time()
    w8 = zfl.what_to_check(f8, {a: "Z" for a in names}, sorted(names))
    assert _t.process_time() - t0 < 2.0 and "refused" not in w8, w8      # 16 read-once inputs: still answered


if __name__ == "__main__":
    print("=" * 72)
    print("ZFL v2 — the table, headless")
    print("=" * 72)
    sec1_one_table_three_instruments()
    sec2_the_cells_are_checked_where_the_eye_is()
    sec3_the_ledger_appears_when_it_is_wanted()
    sec3b_what_the_ground_column_is_actually_for()
    sec4_an_unknown_is_a_question_not_a_gap()
    sec4c_a_number_without_a_value_goes_back_to_the_translator()
    sec4d_a_name_that_multiplies_itself_is_one_number()
    sec4e_a_system_whose_coefficients_are_known_within_tolerance()
    sec7_the_ground_gate_demotes_phantom_words()
    sec7b_the_receipt_tells_what_was_said_from_what_was_done()
    sec7c_number_claims_carry_their_verdict_and_the_root_is_read()
    sec8_the_credit_that_cannot_be_redeemed()
    sec9_the_world_has_a_clock_too()
    sec10_what_the_ground_holds_and_what_to_check()
    sec11_a_public_service_cannot_be_made_to_raise_or_to_stall()
    sec11b_the_cap_counts_repeated_atoms()
    sec11c_the_kernel_trees_caps()
    sec12_a_bound_over_the_whole_box_by_certificate()
    sec13_naive_sets_are_in_the_language()
    sec14_the_model_chain_moves_on()
    sec15_a_convention_changes_the_order_never_the_verdict()
    sec16_a_lone_equals_is_read_by_the_types_of_its_sides()
    sec17_a_clock_beside_a_numeric_claim_never_crashes()
    sec18_a_comparison_can_be_named()
    sec19_ztl_i_degrees()
    sec4b_every_example_runs_and_json_types_are_taken_as_they_come()
    sec5_the_spec_can_build_the_form_and_the_page()
    sec20_a_system_of_equations_is_a_question_too()
    sec21_a_system_in_a_search_region_is_answered_completely()
    sec22_a_system_with_sin_cos_tan_in_a_search_region()
    sec23_one_unknown_in_a_search_region()
    sec24_an_implicit_law_with_parameters_and_scientific_numbers()
    sec25_the_red_team_on_regions()
    sec26_the_cheapest_order_of_checks()
    sec27_a_quantum_question_is_said_not_dropped()
    sec28_a_field_that_is_not_read_is_said()
    sec29_a_wrong_type_at_the_door_is_refused_not_raised()
    sec30_the_reverse_pass_cannot_stall()
    print("=" * 72)
    print("ZFL FOUNDATION GREEN (ZFL2 GREEN) — one table, the genre computed rather than declared,")
    print("errors addressed to the cell the eye is on, and the numeric floor,")
    print("the passport office and the ledger all reachable without choosing")
    print("a tab or learning a syntax. The form and the reference page are")
    print("views over the same spec the validator enforces.")
