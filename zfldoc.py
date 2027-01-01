# -*- coding: utf-8 -*-
"""
The ZFL reference page, generated from the language itself.

The curator asked for a page describing ZFL. Writing one by hand is the
obvious move and the wrong one: a hand-written reference is right on the day
it is written and quietly wrong a month later, and this project spends most
of its effort refusing exactly that arrangement everywhere else. So the page
is GENERATED — the column table from `zfl.COLUMNS`, the operators from the
parser's own tables, the worked example imported from the stand that proves
it runs, the error codes from the validator's source. Nothing here is
retyped, so nothing here can drift.

What stays hand-written is the part a machine cannot supply: why the thing
is shaped this way. That is three paragraphs, and they are marked as prose.

Both languages, side by side in the spec, hand-translated for the reason
given in `zfl`: the vocabulary IS the content.

Run:  python3 tool/zfldoc.py            (writes tool/static/zfl.html)
      python3 tool/zfldoc.py --check    (fails if the codes drifted)
"""
import html
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import zfl                                                      # noqa: E402
import ztljudge                                                  # noqa: E402
from test_zfl import MIXED                                      # noqa: E402

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                   "static", "zfl.html")

# The one-line meaning of each machine-readable code. The codes themselves
# are read out of the validator's source, and `--check` fails if the two
# sets ever differ — so a new code cannot be added without a word about it
# here, and a deleted one cannot linger.
CODE_HELP = {
    "E_EMPTY": ("the table has no rows", "в таблице нет строк"),
    "E_FORM_TYPE": ("a value of the wrong kind where the table is read: `rows` that is not a list of rows, or a "
                    "truth value (true) in a cell that holds text. A number in a cell is read as text written "
                    "without quotes; null and false are an empty cell; true is neither — write the cell as text, "
                    "in quotes",
                    "значение не того вида там, где читается таблица: `rows` — не список строк, либо истинностное "
                    "значение (true) в текстовой ячейке. Число в ячейке читается как текст без кавычек; null и "
                    "false — пустая ячейка; true — ни то ни другое: запишите ячейку текстом, в кавычках"),
    "E_TOOLONG": ("a formula longer than 2000 characters — the readers cost the square "
                  "of the length (4.6 s at 39 KB, 0.21 s at 4 KB, measured 2026-09-24); "
                  "split the question",
                  "формула длиннее 2000 знаков — чтение стоит квадрат длины "
                  "(4,6 с на 39 КБ, 0,21 с на 4 КБ, промерено 24.09.2026); разделите вопрос"),
    "E_TOOMANYEVENTS": ("more than 6 expiry events in one document — the epoch floor reads "
                        "the claim on both sides of each (800 events cost 76.7 s, measured "
                        "2026-09-27); split the question",
                        "больше 6 событий истечения в одном документе — эпохальный пол читает "
                        "утверждение по обе стороны каждого (800 событий — 76,7 с, промерено "
                        "27.09.2026); разделите вопрос"),
    "E_TOOBIG": ("more than 64 atoms in all, or more than 16 distinct comparisons. Atoms named "
                 "more than once are NOT capped (since 2026-11-30): where at most 10 of them meet "
                 "at one place in the formula the exact guarantee is computed; past that the judge "
                 "searches for evidence and says UNSEARCHED where it finds none in time. Rows are not "
                 "capped. Split the question, not the table",
                 "больше 64 атомов всего или больше 16 разных сравнений. Атомы, названные более одного "
                 "раза, НЕ ограничены (с 30.11.2026): где в одном месте формулы сходятся не больше 10 из "
                 "них, точная гарантия считается; дальше судья ищет свидетельство и говорит UNSEARCHED, "
                 "если не нашёл за отведённое. Строки НЕ ограничены. Делить надо вопрос, а не таблицу"),
    "E_NONAME": ("a row without a name", "строка без имени"),
    "E_BADNAME": ("a name a formula could not use",
                  "имя, непригодное для формулы"),
    "E_DUPNAME": ("the same name twice", "имя повторяется"),
    "E_RESERVED": ("a constant, connective or function of the language used as a row name — it silently "
                   "changes the reading",
                   "константа, связка или функция языка в роли имени строки — молча меняет разбор"),
    "E_BOUNDVAR": {"en": "the variable of an integral is also a row — inside integral(f, x, a, b) the x runs over "
                         "[a, b]; give it a letter of its own",
                   "ru": "переменная интеграла совпала с именем строки — внутри integral(f, x, a, b) x пробегает "
                         "[a, b]; дайте ей свою букву",
                   "uk": "змінна інтеграла збіглася з назвою рядка — усередині integral(f, x, a, b) x пробігає "
                         "[a, b]; дайте їй свою літеру",
                   "he": "משתנה האינטגרל זהה לשם של שורה — בתוך integral(f, x, a, b) ה-x רץ על [a, b]; תנו לו אות משלו",
                   "de": "die Variable eines Integrals ist auch eine Zeile — in integral(f, x, a, b) läuft x über "
                         "[a, b]; geben Sie ihr einen eigenen Buchstaben",
                   "fr": "la variable d'une intégrale est aussi une ligne — dans integral(f, x, a, b), x parcourt "
                         "[a, b] ; donnez-lui sa propre lettre",
                   "es": "la variable de una integral también es una fila — en integral(f, x, a, b) la x recorre "
                         "[a, b]; dele una letra propia"},
    "E_STATUS": ("a status outside the four", "статус вне четырёх"),
    "E_SCALE": ("a scale that is not empty/int/decimalK/fracM, or out of bounds",
                "шкала не пустая/int/decimalK/fracM либо вне границ"),
    "E_NOGROUND": ("verified, refuted or defined, with nothing backing it",
                   "проверено, опровергнуто или определено — но без основания"),
    "E_KIND": ("a kind of ground outside the list", "вид основания вне списка"),
    "E_DEGREE": ("a degree that is not a point or interval inside [0, 1], or on a refuted, defined or valued row",
                 "степень вне [0, 1] или не число/интервал, либо на опровергнутой, определённой строке или строке-величине"),
    "W_QZ_FIELD": ("a row names a quantum question (observable / subspace): the kernel judges it by its status alone; "
                   "the lattice reading is the QZ judge's",
                   "строка называет квантовый вопрос (observable / subspace): ядро судит её только по статусу; "
                   "чтение в решётке — у судьи QZ"),
    "W_UNREAD_FIELD": ("a field of the document that the kernel does not read (another reader's, like the QZ judge's "
                       "`functional`, or a misspelt name): said, not dropped in silence; the verdict does not depend on it",
                       "поле документа, которое ядро не читает (чужое, как `functional` судьи QZ, или имя с опечаткой): "
                       "сказано, а не молча отброшено; вердикт от него не зависит"),
    "E_CHECK_COST": ("a cost of checking that is not a non-negative number, or on a defined row",
                     "цена проверки — не неотрицательное число, либо стоит на определённой строке"),
    "E_OBSERVED": ("the known result does not say where it comes from and what it was (world:T, world:F, judge:T, judge:F), "
                   "or there is no claim it is the result of",
                   "у известного результата не сказано, откуда он и какой (world:T, world:F, judge:T, judge:F), либо нет "
                   "утверждения, чей это результат"),
    "E_NEED": ("a threshold that is not a degree inside [0, 1]", "порог — не степень внутри [0, 1]"),
    "W_SEARCH_NOT_PROOF": ("a verified row whose ground is a search that found nothing: it proves no 'none' and no "
                           "'for all', so the row is read as dirty — prove it, or ground the bound the search "
                           "covered",
                           "проверенная строка на поиске, ничего не нашедшем: он не доказывает ни «нет», ни «для всех», "
                           "строка читается как грязная — докажите или обоснуйте границу, которую поиск покрыл"),
    "E_INDEPENDENT": ("independence groups that are not a list of lists of row names, a statement in two groups, "
                      "or text that is neither true nor groups",
                      "группы независимости — не список списков имён строк, утверждение в двух группах, "
                      "или текст — ни true, ни группы"),
    "E_LAW": ("a law that is not a formula over existing rows, an equation between quantities (it belongs under bounds), "
              "a status other than verified or unverified, or a verified law with no ground",
              "закон — не формула над существующими строками, уравнение между величинами (его место — в bounds), "
              "статус не verified и не unverified, или проверенный закон без основания"),
    "E_UNCHECKABLE": ("'no check possible any more' on a statement that is not unverified",
                      "«проверить уже нельзя» у утверждения, которое не unverified"),
    "E_CHOICE": ("'chosen, not checked' on a statement that is not unverified, or together with 'no check possible any more'",
                 "«выбирают, а не проверяют» у утверждения, которое не unverified, или вместе с «проверить уже нельзя»"),
    "E_WHOSE": ("'whose decision' on a statement that is not unverified, on a quantity, or together with 'chosen, not checked' or 'no check possible any more'",
                "«чьё решение» у утверждения, которое не unverified, у величины, или вместе с «выбирают, а не проверяют» или «проверить уже нельзя»"),
    "E_COMPARE_ROW": ("a comparison row that leads back to itself, or a statement definition leaning on a comparison row",
                      "строка-сравнение, ведущая сама к себе, или определение-высказывание, опирающееся на строку-сравнение"),
    "E_TYPE_EQ": ("a statement set equal to a number with `=` — no reading makes a truth value equal to a number",
                  "утверждение приравнено к числу знаком `=` — никакое прочтение не делает истинностное значение числом"),
    "E_CONVENTION": ("a convention also marked as separate measurements, or on a row with no value",
                     "договорённость, помеченная ещё и как отдельные измерения, или на строке без значения"),
    "E_SETS": ("the sets cannot be read, or are over the public limits, or a row has a membership cell's name",
               "множества не читаются, или превышают публичные пределы, или строка носит имя клетки a_in_S"),
    "E_EXPIRY_NO_GROUND": (
        "a clock on a row that has no earned ground to lose",
        "часы на строке, которой нечего терять: истекать может только "
        "заработанное"),
    "E_DIM": ("a dimension outside the list — a ground either supports a "
              "claim or permits it",
              "измерение вне списка — основание либо подпирает утверждение, "
              "либо даёт на него право"),
    "E_DIM_CLASH": ("a ground carries one mark, not two: 'authority' cannot "
                    "be combined with an act, a certificate or another row",
                    "основание несёт одну пометку, а не две: «разрешение» не "
                    "сочетается с актом, сертификатом или другой строкой"),
    "E_FORMULA": ("the defining formula does not parse",
                  "определяющая формула не разбирается"),
    "E_CLAIM": ("the claim does not parse", "утверждение не разбирается"),
    "E_UNKNOWN_NAME": ("a formula names a row that does not exist",
                       "формула называет несуществующую строку"),
    "E_NUMBER_AS_STATEMENT": ("a name with a value is a number, and it stands "
                              "where a statement goes — compare it (x > 0); a "
                              "square is x*x, since ^ is XOR",
                              "имя со значением — число, а стоит на месте "
                              "утверждения — сравните его (x > 0); квадрат — "
                              "x*x, потому что ^ это XOR"),
    "E_NO_VALUE": ("a name the claim reads as a number has no value — "
                   "give it a number, an interval, or ? if it is what "
                   "the question asks for",
                   "имя, которое утверждение читает как число, без "
                   "величины — дайте число, интервал или ?, если его "
                   "и ищут"),
    "E_VALUE_SET": ("a choice between values, {0,10} — that is two rows, "
                    "not one quantity",
                    "выбор между величинами, {0,10} — это две строки, "
                    "а не одна величина"),
    "E_VALUE_FORM": ("a value that is neither a number, an interval nor ?",
                     "величина, которая не число, не интервал и не ?"),
    "E_UNREADABLE": ("the instruments could not read the claim — the "
                     "message says what they choked on",
                     "приборы не смогли прочесть утверждение — в сообщении "
                     "сказано, на чём именно"),
    "E_GROUND_SPACES": ("a ground with a space in it — a ground is one "
                        "word, because it names a document",
                        "основание с пробелом — оно одно слово, потому что "
                        "называет документ"),
    "E_UNIT": ("a unit that cannot be read — a word, optionally with a "
               "power (m2), joined by · or /",
               "единица, которую нельзя прочесть — слово, при желании "
               "со степенью (m2), соединяется через · или /"),
    "W_UNIT_NO_VALUE": ("a unit with no value", "единица без величины"),
    "W_NO_GLOSS": ("no gloss, so nobody can check the name means what it "
                   "seems to",
                   "нет пояснения — некому проверить, то ли значит имя"),
    "W_SOLVED": ("a `?` value was read as the question and solved: EARNED is the "
                 "established answer to 'which values satisfy the claim', not a statement "
                 "about the actual value — to ask whether the claim holds for a real "
                 "input you do not know yet, give its range, e.g. [0,inf]",
                 "величина `?` прочитана как вопрос и найдена: EARNED — установленный "
                 "ответ на «какие значения подходят», а не утверждение о настоящем "
                 "значении — чтобы спросить, выполняется ли утверждение для реального "
                 "неизвестного входа, дайте его интервал, например [0,inf]"),
    "W_SYSTEM_LOCAL": ("several `?` values and a claim of as many equations were read as a SYSTEM and solved: "
                       "each unknown's interval is a cube holding a solution, the only one there (Krawczyk's "
                       "test, checked exactly); solutions outside the cube are not excluded — a system may have "
                       "more than one",
                       "несколько величин `?` и утверждение из стольких же уравнений прочитаны как СИСТЕМА и "
                       "решены: интервалы неизвестных — куб, в котором есть решение, и оно там единственное "
                       "(тест Кравчика, проверен точно); решения вне куба не исключены — у системы их может быть "
                       "несколько"),
    "W_SYSTEM_ALL": ("every unknown (of the system, or the one unknown) carried a search region (? in [a, b]) and the region was "
                     "exhausted: the answer lists ALL the solutions there, each the only one in its cube (none: the "
                     "claim is refuted in the region); a cube may reach out of the region",
                     "у каждой неизвестной (системы или единственной) была область поиска (? in [a, b]), и область исчерпана: ответ "
                     "перечисляет ВСЕ решения в ней, каждое единственное в своём кубе (ни одного — утверждение "
                     "опровергнуто в области); куб может выходить за область"),
    "W_IMPLICIT": ("one unknown with its search region and real parameters, judged by the implicit judge (every "
                   "reading checked exactly): for every parameter value in the box, exactly one solution in the region "
                   "within the interval given; or, when existence or uniqueness is not shown, only that every solution "
                   "lies in it",
                   "одна неизвестная с областью поиска и вещественными параметрами, судья неявных законов (каждое "
                   "чтение проверено точно): при каждом значении параметров из коробки ровно одно решение в области "
                   "внутри данного отрезка; или, если существование либо единственность не показаны, только что все "
                   "решения лежат в нём"),
    "W_REGION_FILTERED": ("one unknown with a search region (? in [a, b]) and an EXACT answer over all the reals: only "
                          "its values in the region are kept; none — the claim is refuted in the region",
                          "одна неизвестная с областью поиска (? in [a, b]) и ТОЧНЫЙ ответ на всей прямой: оставлены "
                          "только его значения в области; ни одного — утверждение опровергнуто в области"),
    "W_REGION_UNUSED": ("a search region (? in [a, b]) is read where the exact solver proved nothing — as many "
                        "equations as ? values, every unknown with its region; here it was not used — or it was searched but "
                        "not exhausted and no solution was certified in it (curves that only touch, or a whole curve "
                        "of solutions: nothing is claimed)",
                        "область поиска (? in [a, b]) читается там, где точный решатель ничего не доказал, — столько "
                        "же уравнений, сколько величин ?, у каждой своя область; здесь она не использована — или обыскана, "
                        "но не исчерпана, и решения в ней не заверено (кривые лишь касаются или решений целая "
                        "кривая: ничего не утверждается)"),
}

PROSE = {
    "en": [
        ("Why a table and not a syntax",
         "Everything you write here is one document: a list of NAMES, each "
         "saying where it stands with you, plus what you CLAIM about them. "
         "There is no genre to declare and no mode to pick. Which "
         "instruments answer — the numeric floor, the passport office, the "
         "ledger, the judge — follows from which cells you filled."),
        ("The one rule underneath",
         "Truth is not granted on credit. A name is verified when a "
         "verification was produced, and the ground column is where you say "
         "what produced it. A name with nothing backing it is not false — it "
         "is dirty, which is an honest third answer and the reason this "
         "logic exists."),
        ("Asking for a number",
         "Put `?` in a value and the row stops being an answer and becomes a "
         "question. `x = ?` with a claim of `x - 10 = 20` is answered: x is "
         "30, and earned. This is the one cell that changes what the machine "
         "DOES — everywhere else you are telling it what you know, and here "
         "you are asking."),
        ("Where formulas survive, and the one cell that reads two ways",
         "In two cells only. In GROUND, when a name is DEFINED by a formula "
         "over other names — that is how self-reference is written, and it "
         "is why the liar needs no special mode. And in CLAIM, which is what "
         "you are actually asserting. Note what the ground cell is doing: "
         "for a verified name it holds `inv-17`, an opaque name the machine "
         "never looks inside and which means nothing but its own identity; "
         "for a defined name it holds `~Tr(L)`, a formula the machine reads "
         "and evaluates. The status decides which, and the form asks again "
         "whenever you change it."),
        ("Two directions in time: what to check, and what was there",
         "The report can read a claim towards its inputs in two ways, and they are not the same. WHAT_TO_CHECK looks "
         "ahead and needs nothing from you: the checks that would settle the claim. INPUTS_FROM_RESULT looks back, and "
         "it comes only if you fill `observed`: the claim's result is already known from outside, so what were its "
         "dirty inputs? The door is open (`key | pick`, observed `world:T`) and the key was not used (key refuted): "
         "then it was the pick. Say where the result comes from. A fact seen in the world is `world:`, and then every "
         "input was T or F. A verdict of ZTL over marks you do not see is `judge:`: its T says vouched, its F only not "
         "vouched, so behind that F an input may have been F or Z. Do not put there the answer of this same table: "
         "a result computed from dirty inputs and forced says nothing about them. Each input comes back with the "
         "values it could have had: one value (pinned), fewer than all (narrowed), or all of them (open: it stays Z). "
         "If no single value fits and the input is read twice, `a & ~a` seen true, the answer is CHANGED BETWEEN READS. "
         "What is found this way is not a check: it stands on the result and the clean inputs being right, no status "
         "moves, and it must not be written down as verified."),
    ],
    "ru": [
        ("Почему таблица, а не синтаксис",
         "Всё, что вы здесь пишете, — один документ: список ИМЁН, каждое из "
         "которых говорит, откуда оно у вас, плюс то, что вы про них "
         "УТВЕРЖДАЕТЕ. Никакого жанра объявлять не надо и режим выбирать не "
         "надо. Какие приборы ответят — числовой пол, паспортный стол, "
         "тетрадь, судья — следует из того, какие клетки вы заполнили."),
        ("Правило, лежащее под всем",
         "Истина не даётся в кредит. Имя проверено, когда проверка "
         "произведена, и колонка «основание» — это место, где вы говорите, "
         "чем именно. Имя без основания не ложно — оно ГРЯЗНОЕ, и это "
         "честный третий ответ, ради которого вся эта логика и существует."),
        ("Как спросить число",
         "Поставьте `?` в величину — и строка перестаёт быть ответом и "
         "становится вопросом. `x = ?` при утверждении `x - 10 = 20` "
         "получает ответ: x равен 30, и заработан. Это единственная клетка, "
         "которая меняет то, что машина ДЕЛАЕТ: везде вы сообщаете ей, что "
         "знаете, а здесь — спрашиваете."),
        ("Где остаются формулы, и клетка, которая читается двояко",
         "Ровно в двух клетках. В ОСНОВАНИИ — когда имя ОПРЕДЕЛЕНО формулой "
         "через другие имена; так пишется самоссылка, и поэтому лжецу не "
         "нужен отдельный режим. И в УТВЕРЖДЕНИИ — том, что вы, собственно, "
         "заявляете. Заметьте, что делает клетка основания: у проверенного "
         "имени там `inv-17` — непрозрачное имя, внутрь которого машина не "
         "смотрит и которое не значит ничего, кроме собственного тождества; "
         "у определённого — `~Tr(L)`, формула, которую машина читает и "
         "вычисляет. Что именно там ждут, решает статус, и форма "
         "переспрашивает, как только вы его меняете."),
        ("Два направления во времени: что проверить и что там было",
         "От утверждения к его входам отчёт умеет идти двумя путями, и это не одно и то же. WHAT_TO_CHECK смотрит "
         "вперёд и ничего от вас не просит: какие проверки решат утверждение. INPUTS_FROM_RESULT смотрит назад и "
         "появляется, только если заполнить `observed`: результат утверждения уже известен со стороны, так чем были его "
         "грязные входы? Дверь открыта (`key | pick`, observed `world:T`), ключом не пользовались (key опровергнуто), - "
         "значит, отмычка. Скажите, откуда результат. Факт, увиденный в мире, - `world:`, тогда каждый вход был T или "
         "F. Вердикт ZTL по пометкам, которых вы не видите, - `judge:`: его T значит «ручаюсь», а F только «не "
         "ручаюсь», и за таким F вход мог быть F или Z. Не пишите туда ответ этой же таблицы: результат, который "
         "вычислен из грязных входов и вынужден, ничего о них не говорит. О каждом входе сказано, какие значения он "
         "мог иметь: одно (pinned), не все (narrowed) или любое (open: остаётся Z). Если не подходит ни одно значение, "
         "а вход читается дважды, как в `a & ~a`, которое оказалось истинным, ответ - CHANGED BETWEEN READS: вход "
         "изменился между чтениями. Найденное так - не проверка: оно держится на том, что верны результат и чистые "
         "входы, статусы не меняются, и записывать его как проверенное нельзя."),
    ],
    "uk": [
        ("Чому таблиця, а не синтаксис",
         "Усе, що ви тут пишете, — один документ: перелік ІМЕН, кожне каже, звідки воно у вас, плюс те, що ви про них СТВЕРДЖУЄТЕ. Немає жанру, який треба оголосити, і немає режиму, який треба обрати. Які прилади відповідять — числова підлога, паспортний стіл, зошит, суддя — випливає з того, які клітинки ви заповнили."),
        ("Одне правило під усім",
         "Істина не видається в кредит. Ім'я перевірене тоді, коли перевірку справді зробили, і стовпець підстави — це місце, де ви кажете, що саме її зробило. Ім'я, під яким нічого немає, не хибне — воно неперевірене, і це чесна третя відповідь, заради якої ця логіка й існує."),
        ("Коли ви питаєте число",
         "Поставте `?` у величину — і рядок перестає бути відповіддю й стає питанням. `x = ?` разом із твердженням `x - 10 = 20` має відповідь: x дорівнює 30, і це зароблено. Це єдина клітинка, яка змінює те, що машина РОБИТЬ: скрізь інде ви кажете їй, що знаєте, а тут — питаєте."),
        ("Де живуть формули і яка клітинка читається двояко",
         "Лише у двох клітинках. У ПІДСТАВІ, коли ім'я ВИЗНАЧЕНЕ формулою через інші імена — саме так пишеться самопосилання, і саме тому брехунові не потрібен окремий режим. І у ТВЕРДЖЕННІ, яке ви насправді й заявляєте. Зверніть увагу, що робить клітинка підстави: у перевіреного імені там `inv-17` — непрозоре ім'я, всередину якого машина ніколи не дивиться; у визначеного там `~Tr(L)` — формула, яку машина читає й обчислює. Вирішує статус, і форма перепитує щоразу, коли ви його міняєте."),
    ],
    "he": [
        ("למה טבלה ולא תחביר",
         "כל מה שאתם כותבים כאן הוא מסמך אחד: רשימת שמות, כל אחד אומר מאיפה הוא הגיע אליכם, ובנוסף מה אתם טוענים עליהם. אין ז'אנר להכריז עליו ואין מצב לבחור. אילו כלים יענו — הרצפה המספרית, לשכת הדרכונים, הפנקס, השופט — נובע מאילו תאים מילאתם."),
        ("הכלל האחד שמתחת לכול",
         "אמת אינה ניתנת באשראי. שם מאומת כאשר אימות באמת נעשה, ועמודת האסמכתא היא המקום שבו אתם אומרים מה עשה אותו. שם שאין דבר מאחוריו איננו שקרי — הוא לא אומת, וזו תשובה שלישית ישרה, והסיבה שהלוגיקה הזו קיימת."),
        ("כששואלים מספר",
         "שימו `?` בערך והשורה מפסיקה להיות תשובה והופכת לשאלה. `x = ?` יחד עם הטענה `x - 10 = 20` נענית: x הוא 30, ומאומת. זה התא היחיד שמשנה את מה שהמכונה עושה — בכל מקום אחר אתם מספרים לה מה אתם יודעים, וכאן אתם שואלים."),
        ("היכן שורדות הנוסחאות, והתא שנקרא בשתי דרכים",
         "בשני תאים בלבד. באסמכתא, כששם מוגדר על ידי נוסחה מעל שמות אחרים — כך נכתבת הפניה עצמית, ולכן פרדוקס השקרן אינו זקוק למצב מיוחד. ובטענה, שהיא מה שאתם באמת מצהירים. שימו לב מה עושה תא האסמכתא: אצל שם מאומת הוא מחזיק `inv-17`, שם אטום שהמכונה לעולם אינה מציצה לתוכו; אצל שם מוגדר הוא מחזיק `~Tr(L)`, נוסחה שהמכונה קוראת ומחשבת. המעמד מכריע, והטופס שואל שוב בכל פעם שאתם משנים אותו."),
    ],
    "de": [
        ("Warum eine Tabelle und keine Syntax",
         "Alles, was Sie hier schreiben, ist EIN Dokument: eine Liste von NAMEN, jeder sagt, woher er bei Ihnen steht, dazu das, was Sie über sie BEHAUPTEN. Es gibt keine Gattung zu erklären und keinen Modus zu wählen. Welche Instrumente antworten — die Zahlenebene, das Passamt, das Buch, der Richter — ergibt sich daraus, welche Zellen Sie gefüllt haben."),
        ("Die eine Regel darunter",
         "Wahrheit wird nicht auf Kredit gewährt. Ein Name ist geprüft, wenn eine Prüfung stattgefunden hat, und die Spalte Grundlage ist der Ort, an dem Sie sagen, was sie hervorgebracht hat. Ein Name ohne etwas dahinter ist nicht falsch — er ist ungeprüft, und das ist eine ehrliche dritte Antwort und der Grund, warum es diese Logik gibt."),
        ("Wenn Sie nach einer Zahl fragen",
         "Setzen Sie `?` in einen Wert, und die Zeile ist keine Antwort mehr, sondern eine Frage. `x = ?` mit der Behauptung `x - 10 = 20` wird beantwortet: x ist 30, und verdient. Das ist die einzige Zelle, die ändert, was die Maschine TUT — überall sonst sagen Sie ihr, was Sie wissen, und hier fragen Sie."),
        ("Wo Formeln überleben, und die eine Zelle mit zwei Lesarten",
         "Nur in zwei Zellen. In der GRUNDLAGE, wenn ein Name durch eine Formel über andere Namen DEFINIERT wird — so schreibt man Selbstbezug, und darum braucht der Lügner keinen eigenen Modus. Und in der BEHAUPTUNG, die Sie tatsächlich aufstellen. Beachten Sie, was die Grundlagenzelle tut: bei einem geprüften Namen hält sie `inv-17`, einen undurchsichtigen Namen, in den die Maschine nie hineinsieht; bei einem definierten Namen `~Tr(L)`, eine Formel, die sie liest und auswertet. Der Status entscheidet, und das Formular fragt neu, sobald Sie ihn ändern."),
    ],
    "fr": [
        ("Pourquoi un tableau et non une syntaxe",
         "Tout ce que vous écrivez ici est UN document : une liste de NOMS, chacun disant d'où il vous vient, plus ce que vous AFFIRMEZ à leur sujet. Aucun genre à déclarer, aucun mode à choisir. Quels instruments répondent — le socle numérique, le bureau des passeports, le registre, le juge — découle des cases que vous avez remplies."),
        ("La règle unique en dessous",
         "La vérité ne se donne pas à crédit. Un nom est vérifié quand une vérification a bien eu lieu, et la colonne fondement est l'endroit où vous dites ce qui l'a produite. Un nom sans rien derrière n'est pas faux — il est non vérifié, ce qui est une troisième réponse honnête et la raison d'être de cette logique."),
        ("Quand vous demandez un nombre",
         "Mettez `?` dans une valeur et la ligne cesse d'être une réponse pour devenir une question. `x = ?` avec l'affirmation `x - 10 = 20` reçoit sa réponse : x vaut 30, et c'est acquis. C'est la seule case qui change ce que la machine FAIT — partout ailleurs vous lui dites ce que vous savez, ici vous demandez."),
        ("Où survivent les formules, et la case qui se lit de deux façons",
         "Dans deux cases seulement. Dans le FONDEMENT, quand un nom est DÉFINI par une formule sur d'autres noms — c'est ainsi que s'écrit l'autoréférence, et c'est pourquoi le menteur n'a besoin d'aucun mode spécial. Et dans l'AFFIRMATION, qui est ce que vous avancez réellement. Notez ce que fait la case fondement : pour un nom vérifié elle contient `inv-17`, un nom opaque dans lequel la machine ne regarde jamais ; pour un nom défini, `~Tr(L)`, une formule qu'elle lit et évalue. Le statut tranche, et le formulaire redemande dès que vous le changez."),
    ],
    "es": [
        ("Por qué una tabla y no una sintaxis",
         "Todo lo que escribe aquí es UN documento: una lista de NOMBRES, cada uno diciendo de dónde le viene, más lo que usted AFIRMA sobre ellos. No hay género que declarar ni modo que elegir. Qué instrumentos responden — el suelo numérico, la oficina de pasaportes, el registro, el juez — se sigue de qué casillas rellenó."),
        ("La única regla por debajo",
         "La verdad no se concede a crédito. Un nombre está verificado cuando una verificación ocurrió de veras, y la columna fundamento es donde usted dice qué la produjo. Un nombre sin nada detrás no es falso — está sin verificar, que es una tercera respuesta honesta y la razón de ser de esta lógica."),
        ("Cuando usted pide un número",
         "Ponga `?` en un valor y la fila deja de ser una respuesta para volverse una pregunta. `x = ?` junto con la afirmación `x - 10 = 20` tiene respuesta: x es 30, y ganado. Es la única casilla que cambia lo que la máquina HACE — en todas las demás usted le cuenta lo que sabe, y aquí pregunta."),
        ("Dónde sobreviven las fórmulas, y la casilla que se lee de dos maneras",
         "Solo en dos casillas. En el FUNDAMENTO, cuando un nombre se DEFINE por una fórmula sobre otros nombres — así se escribe la autorreferencia, y por eso el mentiroso no necesita ningún modo especial. Y en la AFIRMACIÓN, que es lo que usted sostiene de verdad. Fíjese en lo que hace la casilla fundamento: para un nombre verificado guarda `inv-17`, un nombre opaco dentro del cual la máquina nunca mira; para uno definido, `~Tr(L)`, una fórmula que lee y evalúa. El estado decide, y el formulario vuelve a preguntar en cuanto usted lo cambia."),
    ],
}

# The abbreviation is spelled out in the title on purpose: one letter apart
# from ZTL, and a reader who has just come from the papers will otherwise
# take it for a typo.
HEAD = {"en": ("ZFL — Zero-trust Formal Language, the language of the "
               "studio (ZTL is the logic; ZFL is how you write for it)", "column", "required",
               "always", "in context", "no", "operators", "error codes",
               "a worked example", "means", "status", "ground",
               "what it is", "options / examples", "the document itself",
               "value", "the columns of a row", "what can go in a value",
               "arithmetic"),
        "ru": ("ZFL — Zero-trust Formal Language, язык студии "
               "(ZTL — сама логика, ZFL — то, как для неё пишут)", "колонка", "обязательна",
               "всегда", "по условию", "нет", "операторы", "коды ошибок",
               "разобранный пример", "значит", "статус", "основание",
               "что это", "варианты / примеры", "сам документ",
               "величина", "колонки строки", "что можно писать в величине",
               "арифметика"),
        "uk": ("ZFL — Zero-trust Formal Language, мова студії (ZTL — це логіка; ZFL — як для неї писати)",
               "стовпець",
               "обов'язково",
               "завжди",
               "за контекстом",
               "ні",
               "оператори",
               "коди помилок",
               "розібраний приклад",
               "означає",
               "статус",
               "підстава",
               "що це",
               "варіанти / приклади",
               "сам документ",
               "величина",
               "стовпці рядка",
               "що може бути величиною",
               "арифметика"),
        "he": ("ZFL — Zero-trust Formal Language, שפת הסטודיו (ZTL היא הלוגיקה; ZFL היא איך כותבים עבורה)",
               "עמודה",
               "חובה",
               "תמיד",
               "לפי ההקשר",
               "לא",
               "אופרטורים",
               "קודי שגיאה",
               "דוגמה מפורטת",
               "פירושו",
               "מעמד",
               "אסמכתא",
               "מה זה",
               "אפשרויות / דוגמאות",
               "המסמך עצמו",
               "ערך",
               "עמודות של שורה",
               "מה יכול להיות ערך",
               "חשבון"),
        "de": ("ZFL — Zero-trust Formal Language, die Sprache des Studios (ZTL ist die Logik; ZFL ist, wie man dafür schreibt)",
               "Spalte",
               "Pflicht",
               "immer",
               "je nach Kontext",
               "nein",
               "Operatoren",
               "Fehlercodes",
               "ein durchgerechnetes Beispiel",
               "bedeutet",
               "Status",
               "Grundlage",
               "was es ist",
               "Optionen / Beispiele",
               "das Dokument selbst",
               "Wert",
               "die Spalten einer Zeile",
               "was ein Wert sein darf",
               "Arithmetik"),
        "fr": ("ZFL — Zero-trust Formal Language, le langage du studio (ZTL est la logique ; ZFL est la façon d'écrire pour elle)",
               "colonne",
               "obligatoire",
               "toujours",
               "selon le contexte",
               "non",
               "opérateurs",
               "codes d'erreur",
               "un exemple traité",
               "signifie",
               "statut",
               "fondement",
               "ce que c'est",
               "options / exemples",
               "le document lui-même",
               "valeur",
               "les colonnes d'une ligne",
               "ce qui peut être une valeur",
               "arithmétique"),
        "es": ("ZFL — Zero-trust Formal Language, el lenguaje del estudio (ZTL es la lógica; ZFL es cómo se escribe para ella)",
               "columna",
               "obligatorio",
               "siempre",
               "según el contexto",
               "no",
               "operadores",
               "códigos de error",
               "un ejemplo resuelto",
               "significa",
               "estado",
               "fundamento",
               "qué es",
               "opciones / ejemplos",
               "el documento mismo",
               "valor",
               "las columnas de una fila",
               "qué puede ser un valor",
               "aritmética"),
        }


def column_examples(key):
    """The examples a column advertises, read off the spec."""
    return (zfl.column(key) or {}).get("eg", [])


def codes_in_source():
    """The codes the validator actually raises, read out of it."""
    src = open(zfl.__file__, encoding="utf-8").read()
    return set(re.findall(r'"([EW]_[A-Z_]+)"', src))


# What each symbol MEANS. The symbols themselves are read out of the
# judge's own table below, and `--check` fails if one of them turns up
# without a meaning here — a reference that lists a symbol it cannot
# explain is worse than one that omits it.
# HOW A CLAIM'S TEXT IS READ (2026-09-28, red team PR #5: stated nowhere
# before, and one reading differs from the usual convention). MEASURED on
# ztljudge.formalize; the stand test_redteam_uncovered.py pins it.
PRECEDENCE = {
    "en": "Binding, strongest first: ~, then & > | > ^ > -> > = (also <->). "
          "Every connective is left-associative: a & b | c is (a & b) | c, and "
          "a -> b -> c is (a -> b) -> c, NOT a -> (b -> c). Write the brackets "
          "when you mean the other reading.",
    "ru": "Связывание, от сильного к слабому: ~, затем & > | > ^ > -> > = (он же <->). "
          "Все связки левоассоциативны: a & b | c — это (a & b) | c, а "
          "a -> b -> c — это (a -> b) -> c, НЕ a -> (b -> c). Если имеете в виду "
          "другое прочтение, ставьте скобки.",
}

OP_HELP = {
    "&": ("and", "и"), "|": ("or", "или"), "->": ("if … then", "если … то"),
    "^": ("exactly one of", "ровно одно из"),
    # (2026-11-05) `=` is read by the TYPES of its two sides (zfl.eq_kinds): numbers -> numeric equality, statements
    # -> the biconditional, a statement against a number -> E_TYPE_EQ. Before, the reading depended on whether ANY row
    # had a value, and two of six documents of a blind formalization audit died on `p = (x > 1)`.
    "=": ("the same value: between numbers numeric equality (x - 10 = 20), between statements the same TRUTH value "
          "(p = q, p = (x > 1)); a statement set equal to a number is refused",
          "то же значение: между числами — числовое равенство (x - 10 = 20), между утверждениями — то же ИСТИННОСТНОЕ "
          "значение (p = q, p = (x > 1)); утверждение, приравненное к числу, — отказ"),
    "~": ("not", "не"),
    "Tr(x)": ("the value of the row x — this is how self-reference is "
              "written", "значение строки x — так пишется самоссылка"),
    "<=": ("at most", "не больше"), ">=": ("at least", "не меньше"),
    "==": ("numeric equality — for quantities only, not for rows", "числовое равенство — только для величин, не для строк"), "<": ("less than", "меньше"),
    ">": ("greater than", "больше"),
}


# The three shapes a VALUE cell can take. `?` was documented as one of them
# in a clause at the end of a help line, which the curator rightly called
# not designating it: it is not a formatting option among others, it is the
# switch that turns the judge into a SOLVER. Every example the value column
# offers must appear here, checked below, so a fourth form cannot be added
# without a word about what it does.
VALUE_HELP = {
    "? in [0,2]": ("the quantity the question asks for, SEARCHED in [0,2]. Where the exact solver proves nothing — "
                   "one such row and one equation, or a system (as many rows as equations) — the whole region is "
                   "examined and the answer is complete: every solution there, each the only one in its interval "
                   "(cube), or none (refuted); an exact answer (x*x = 2 -> ±√2) is kept, and the region said unused",
                   "искомая величина, которую ИЩУТ в [0,2]. Где точный решатель ничего не доказывает — одна такая "
                   "строка и одно уравнение или система (строк столько же, сколько уравнений), — осматривается вся "
                   "область, и ответ полный: все решения в ней, каждое единственное в своём отрезке (кубе), или ни "
                   "одного (опровергнуто); точный ответ (x*x = 2 -> ±√2) остаётся, а область помечается "
                   "неиспользованной"),
    "1500": ("a number you have measured or read off a document",
             "число, которое вы измерили или прочли в документе"),
    "[0,10]": ("a box: somewhere in this range, and the machine keeps the "
               "range rather than picking a point. Both ends are INCLUDED; "
               "for a strict bound put it in the claim — `x > 0`. Write it "
               "backwards, [10,0], and you get E: the row names nothing, "
               "which is a verdict rather than a typo",
               "коробка: где-то в этих пределах, и машина хранит пределы, "
               "а не выбирает точку. Обе границы ВКЛЮЧЕНЫ; строгую границу "
               "пишите в утверждении — `x > 0`. Напишете наоборот, [10,0], "
               "получите E: строка не называет ничего, и это вердикт, "
               "а не опечатка"),
    "?": ("A QUESTION. You do not know it and you are asking. If the rest of "
          "the table determines it, the solver answers with the value AND "
          "the provenance it inherited — `x = 30, earned`. If it does not, "
          "you get told what would settle it.",
          "ВОПРОС. Вы его не знаете и спрашиваете. Если остальная таблица "
          "его определяет, решатель отвечает величиной И происхождением, "
          "которое она унаследовала — `x = 30, заработано`. Если не "
          "определяет — вам скажут, что это решит."),
}


# ARITHMETIC, which the reference did not mention at all until the curator
# pointed it out: `x - 10 = 20` works and nothing on this page said `-`
# existed. The symbols are read out of the numeric reader's own tag table,
# so a fifth operation cannot appear there without appearing here.
ARITH_HELP = {
    "+": ("plus", "плюс"), "-": ("minus", "минус"),
    "*": ("times", "умножить"), "/": ("divided by", "разделить"),
    "sum(a,b,…)": ("the sum of several — the same as a + b + …",
                   "сумма нескольких — то же, что a + b + …"),
    "sqrt(x)": ("the square root — a proved enclosure, exact where the root is "
                "rational; a negative quantity has no reading; the solver does not "
                "solve for a quantity under a root",
                "квадратный корень — доказанная вилка, точная там, где корень "
                "рационален; у отрицательной величины прочтения нет; неизвестное "
                "под корнем решатель не ищет"),
    'exp(x), ln(x), log10(x)': {'en': 'exponent and logarithms — each value a proved bracket of two rationals, never a rounding; ln and log10 of a quantity that may be 0 or below have no reading there', 'ru': 'экспонента и логарифмы — каждое значение доказанная вилка из двух дробей, а не округление; у ln и log10 от величины, которая может быть 0 или меньше, там прочтения нет', 'uk': 'експонента й логарифми — кожне значення доведена вилка з двох дробів, а не округлення; ln і log10 від величини, що може бути 0 або менше, там не мають прочитання', 'he': 'מעריכית ולוגריתמים — כל ערך הוא מזלג מוכח של שני שברים, לא עיגול; ל-ln ול-log10 של גודל שעשוי להיות 0 או פחות אין שם קריאה', 'de': 'Exponential und Logarithmen — jeder Wert eine bewiesene Klammer aus zwei Brüchen, nie eine Rundung; ln und log10 einer Größe, die 0 oder kleiner sein kann, haben dort keine Lesung', 'fr': "exponentielle et logarithmes — chaque valeur est un encadrement prouvé par deux fractions, jamais un arrondi ; ln et log10 d'une grandeur pouvant valoir 0 ou moins n'y ont pas de lecture", 'es': 'exponencial y logaritmos — cada valor es una horquilla probada de dos fracciones, nunca un redondeo; ln y log10 de una magnitud que puede ser 0 o menos no tienen lectura allí'},
    'sin(x), cos(x), tan(x), atan(x)': {'en': 'trigonometry in radians — proved brackets; over a range, sin and cos take ±1 wherever an extremum may lie inside', 'ru': 'тригонометрия в радианах — доказанные вилки; на диапазоне sin и cos берут ±1 везде, где внутри может лежать экстремум', 'uk': 'тригонометрія в радіанах — доведені вилки; на діапазоні sin і cos беруть ±1 скрізь, де всередині може бути екстремум', 'he': 'טריגונומטריה ברדיאנים — מזלגות מוכחים; על תחום, sin ו-cos לוקחים ±1 בכל מקום שבו עשוי להיות קיצון בפנים', 'de': 'Trigonometrie im Bogenmaß — bewiesene Klammern; über einen Bereich nehmen sin und cos ±1 an, wo innen ein Extremum liegen kann', 'fr': "trigonométrie en radians — encadrements prouvés ; sur un intervalle, sin et cos prennent ±1 là où un extremum peut se trouver à l'intérieur", 'es': 'trigonometría en radianes — horquillas probadas; en un rango, sin y cos toman ±1 donde pueda haber un extremo dentro'},
    'pow(x, y), min(a, b), max(a, b)': {'en': 'power (x > 0, or an integer exponent exactly), the smaller and the larger of two', 'ru': 'степень (x > 0 или точно при целом показателе), меньшее и большее из двух', 'uk': 'степінь (x > 0 або точно при цілому показнику), менше й більше з двох', 'he': 'חזקה (x > 0, או בדיוק במעריך שלם), הקטן והגדול מבין שניים', 'de': 'Potenz (x > 0 oder exakt bei ganzzahligem Exponenten), das Kleinere und das Größere von zweien', 'fr': 'puissance (x > 0, ou exactement pour un exposant entier), le plus petit et le plus grand de deux', 'es': 'potencia (x > 0, o exacta con exponente entero), el menor y el mayor de dos'},
    'pi': {'en': 'the constant pi — a proved bracket 3.14159265… < pi < 3.14159266…, so `pi == 3.14159265` is refuted and an equality with pi is never forced', 'ru': 'константа пи — доказанная вилка 3,14159265… < пи < 3,14159266…, поэтому `pi == 3.14159265` опровергнуто, а равенство с пи никогда не вынуждено', 'uk': 'константа пі — доведена вилка 3,14159265… < пі < 3,14159266…, тож `pi == 3.14159265` спростовано, а рівність із пі ніколи не вимушена', 'he': 'הקבוע פאי — מזלג מוכח 3.14159265… < pi < 3.14159266…, ולכן `pi == 3.14159265` מופרך ושוויון עם פאי לעולם אינו מחויב', 'de': 'die Konstante Pi — eine bewiesene Klammer 3,14159265… < pi < 3,14159266…, daher ist `pi == 3.14159265` widerlegt und eine Gleichheit mit Pi nie erzwungen', 'fr': "la constante pi — un encadrement prouvé 3,14159265… < pi < 3,14159266…, donc `pi == 3.14159265` est réfuté et une égalité avec pi n'est jamais forcée", 'es': 'la constante pi — una horquilla probada 3,14159265… < pi < 3,14159266…, así que `pi == 3.14159265` queda refutado y una igualdad con pi nunca es forzada'},
    'integral(f, x, a, b)': {'en': "the definite integral of f over x from a to b — x is the integration variable, not a row; the studio searches a certificate (a partition with a Taylor, monotone or interval leaf per piece), the kernel checks it and gives an enclosure valid for EVERY value of f's quantities and of the limits; limits may be ranges; if no certificate is found the answer stays open, never a guess", 'ru': 'определённый интеграл f по x от a до b — x переменная интегрирования, не строка; студия ищет сертификат (разбиение с листом Тейлора, монотонности или интервала на каждом куске), ядро его проверяет и даёт вилку, верную для ЛЮБЫХ значений величин f и пределов; пределы могут быть диапазонами; если сертификат не найден, ответ остаётся открытым, а не угаданным', 'uk': 'визначений інтеграл f за x від a до b — x змінна інтегрування, не рядок; студія шукає сертифікат (розбиття з листом Тейлора, монотонності чи інтервалу на кожному шматку), ядро його перевіряє й дає вилку, правильну для БУДЬ-ЯКИХ значень величин f і меж; межі можуть бути діапазонами; якщо сертифікат не знайдено, відповідь лишається відкритою, а не вгаданою', 'he': 'האינטגרל המסוים של f לפי x מ-a עד b — x הוא משתנה האינטגרציה, לא שורה; הסטודיו מחפש תעודה (חלוקה עם עלה טיילור, מונוטוני או קטע לכל חתיכה), הליבה בודקת אותה ונותנת מזלג שתקף לכל ערך של גדלי f ושל הגבולות; הגבולות יכולים להיות תחומים; אם לא נמצאה תעודה התשובה נשארת פתוחה, לעולם לא ניחוש', 'de': 'das bestimmte Integral von f über x von a bis b — x ist die Integrationsvariable, keine Zeile; das Studio sucht ein Zertifikat (eine Zerlegung mit einem Taylor-, Monotonie- oder Intervallblatt je Stück), der Kern prüft es und liefert eine Einschließung, die für JEDEN Wert der Größen von f und der Grenzen gilt; Grenzen dürfen Bereiche sein; ohne Zertifikat bleibt die Antwort offen, nie geraten', 'fr': "l'intégrale définie de f selon x de a à b — x est la variable d'intégration, pas une ligne ; le studio cherche un certificat (une partition avec une feuille de Taylor, monotone ou d'intervalle par morceau), le noyau le vérifie et donne un encadrement valable pour TOUTE valeur des grandeurs de f et des bornes ; les bornes peuvent être des intervalles ; sans certificat la réponse reste ouverte, jamais devinée", 'es': 'la integral definida de f en x de a a b — x es la variable de integración, no una fila; el estudio busca un certificado (una partición con una hoja de Taylor, monótona o de intervalo por trozo), el núcleo lo comprueba y da una horquilla válida para CUALQUIER valor de las magnitudes de f y de los límites; los límites pueden ser rangos; si no hay certificado la respuesta queda abierta, nunca adivinada'},
    "( )": ("brackets, to say what goes first",
            "скобки — чтобы сказать, что раньше"),
    "-x": ("a leading minus: the sign of a term, not the operation between "
           "two — `-x + 100 = 70` is a fair question and was not accepted "
           "until 2026-08-13",
           "минус в начале: знак самого члена, а не действие между двумя — "
           "`-x + 100 = 70` законный вопрос, и до 2026-08-13 он не "
           "принимался"),
}


def arithmetic():
    """The operations the numeric reader accepts, from its own table."""
    import znumjudge
    src = open(znumjudge.__file__, encoding="utf-8").read()
    m = re.search(r'_TAG = \{([^}]*)\}', src)
    ops = re.findall(r'"([^"]+)":', m.group(1)) if m else []
    # THE CALLS, like the symbols, come from the reader: a function is listed
    # only if the reader has its branch (sqrt was in the core five days before
    # any reader produced it, 2026-09-24).
    calls = [c for c, probe in (("sum(a,b,…)", "^sum\\("), ("sqrt(x)", 'startswith("sqrt(")'),
                                ("exp(x), ln(x), log10(x)", "exp|ln|log10|atan"),
                                ("sin(x), cos(x), tan(x), atan(x)", "tan|sin|cos"),
                                ("pow(x, y), min(a, b), max(a, b)", "pow|min|max"),
                                ("pi", 's == "pi"'),
                                ("integral(f, x, a, b)", 'startswith("integral(")'))
             if probe in src]
    return sorted(ops) + calls + ["( )", "-x"]


def operators():
    """One operator set for the whole language, taken from the parsers
    rather than retyped: the propositional connectives from the judge's own
    table, the comparisons from the numeric floor's."""
    binops = sorted({k for k in ztljudge.BINOPS if k.isascii()})
    return binops + ["~", "Tr(x)"] + ["<=", ">=", "==", "<", ">"]


def _esc(s):
    return html.escape(str(s), quote=True)


def pick(entry, lang):
    """A localised string, however it is stored. Two-language entries were
    written as positional tuples `(en, ru)`, which cannot hold a third
    language at all; new ones are dicts keyed by code. Both are read here so
    that adding a language never means rewriting the ones already written,
    and a code with no translation yet shows its English rather than a gap."""
    if isinstance(entry, dict):
        return entry.get(lang) or entry["en"]
    return entry[1] if lang == "ru" and len(entry) > 1 else entry[0]


def render(lang="en"):
    spec = zfl.form_spec(lang)
    h = HEAD.get(lang) or HEAD["en"]
    parts = [f"<h1>{_esc(h[0])}</h1>"]
    for title, body in (PROSE.get(lang) or PROSE["en"]):
        parts.append(f"<h2>{_esc(title)}</h2><p>{_esc(body)}</p>")

    # a heading is a phrase, not a word with an English plural glued on:
    # "колонкаs" is what that shortcut produced, and it was visible on the
    # first look at the Russian page
    parts.append(f"<h2>{_esc(h[16])}</h2><table><tr>"
                 f"<th>{_esc(h[1])}</th><th>{_esc(h[12])}</th>"
                 f"<th>{_esc(h[2])}</th><th>{_esc(h[13])}</th></tr>")
    for c in spec["columns"]:
        req = (h[3] if c["required"]
               else h[4] if c["required_when"] else h[5])
        opts = ""
        if c.get("options"):
            opts = " · ".join(_esc(o["label"]) for o in c["options"] if
                              o["label"])
        eg = " · ".join(_esc(e) for e in c.get("eg", []))
        extra = opts or eg
        cls = ' class="adv"' if c["advanced"] else ""
        parts.append(f"<tr{cls}><td><b>{_esc(c['label'])}</b></td>"
                     f"<td>{_esc(c['help'])}</td><td>{_esc(req)}</td>"
                     f"<td>{extra}</td></tr>")
    parts.append("</table>")

    parts.append(f"<h2>{_esc(h[14])}</h2><table><tr>"
                 f"<th>{_esc(h[1])}</th><th>{_esc(h[12])}</th>"
                 f"<th>{_esc(h[2])}</th><th>{_esc(h[13])}</th></tr>")
    for c in spec["document"]:
        req = h[3] if c["required"] else h[5]
        eg = " · ".join(_esc(e) for e in c.get("eg", []))
        opts = " · ".join(_esc(o["label"]) for o in c.get("options", []))
        parts.append(f"<tr><td><b>{_esc(c['label'])}</b></td>"
                     f"<td>{_esc(c['help'])}</td><td>{_esc(req)}</td>"
                     f"<td>{opts or eg}</td></tr>")
    parts.append("</table>")

    parts.append(f"<h2>{_esc(h[6])}</h2><table>")
    for op in operators():
        en, ru = OP_HELP.get(op, ("—", "—"))
        parts.append(f"<tr><td><code>{_esc(op)}</code></td>"
                     f"<td>{_esc(pick((en, ru), lang))}</td></tr>")
    parts.append("</table>")
    parts.append(f"<p>{_esc(pick(PRECEDENCE, lang))}</p>")

    parts.append(f"<h2>{_esc(h[18])}</h2><table>")
    for op in arithmetic():
        parts.append(f"<tr><td><code>{_esc(op)}</code></td>"
                     f"<td>{_esc(pick(ARITH_HELP.get(op, ('—', '—')), lang))}</td></tr>")
    parts.append("</table>")

    parts.append(f"<h2>{_esc(h[17])}</h2><table>")
    for form in column_examples("value"):
        en, ru = VALUE_HELP.get(form, ("—", "—"))
        parts.append(f"<tr><td><code>{_esc(form)}</code></td>"
                     f"<td>{_esc(pick((en, ru), lang))}</td></tr>")
    parts.append("</table>")

    parts.append(f"<h2>{_esc(h[8])}</h2><table><tr>"
                 f"<th>{_esc(h[1])}</th><th>{_esc(h[9])}</th>"
                 f"<th>{_esc(h[10])}</th><th>{_esc(h[11])}</th>"
                 f"<th>{_esc(h[15])}</th></tr>")
    for r in MIXED["rows"]:
        parts.append("<tr>" + "".join(
            f"<td>{_esc(r.get(k, '') or '—')}</td>"
            for k in ("name", "means", "status", "ground", "value")) + "</tr>")
    parts.append("</table>")
    parts.append(f"<p><b>{_esc(spec['document'][0]['label'])}:</b> "
                 f"<code>{_esc(MIXED['claim'])}</code></p>")

    parts.append(f"<h2>{_esc(h[7])}</h2><table>")
    for code in sorted(codes_in_source()):
        parts.append(f"<tr><td><code>{_esc(code)}</code></td>"
                     f"<td>{_esc(pick(CODE_HELP.get(code, ('—', '—')), lang))}</td></tr>")
    parts.append("</table>")
    parts.append(render_output(lang))
    return "\n".join(parts)


# ------------------------------------------------------------ what comes back
#
# WHAT COMES BACK (2026-12-02, the curator: «генерируй»). The page described
# only what goes IN; what comes out lived in the code, and the site described
# it by hand — which drifts at the first change. So the same discipline as the
# codes: every disposition, warranty grade, passport kind and report section is
# READ OUT OF THE SOURCE, and `--check` fails on one the page cannot explain.
# The dispositions, grades and kinds come from the copies of the core both trees
# share byte for byte; the report sections from this tree's zfl.py (the core's
# and the studio's differ, so the page shows the sections ITS zfl.py produces,
# and an entry written for the other tree is noted, not rendered).

def dispositions_in_source():
    """The dispositions the judge can return (ztljudge.DISPOSITIONS)."""
    return set(ztljudge.DISPOSITIONS)


def grades_in_source():
    """The warranty grades zverify.grade can return, read out of it."""
    import zverify
    src = open(zverify.__file__, encoding="utf-8").read()
    body = src[src.index("def _grade("):]
    body = body[:body.index("\ndef ", 1)]
    return set(re.findall(r'"([a-z][a-z-]+)"', body.split("ats = atoms")[1]))


def passport_kinds_in_source():
    """The passport kinds zpassport emits, read out of it."""
    import zpassport
    src = open(zpassport.__file__, encoding="utf-8").read()
    return set(re.findall(r'\("([A-Z]{4,})",', src))


def report_fields_in_source():
    """The report's sections and the fields run() adds to them, read out of zfl.py."""
    src = open(zfl.__file__, encoding="utf-8").read()
    secs = set(re.findall(r'report\["([a-z_]+)"\] *=', src))
    subs = {f"{a}.{b}" for a, b in re.findall(r'report\["([a-z_]+)"\]\["([a-z_]+)"\] *=', src)}
    return secs | subs


OUT_HEAD = {
    "en": ("What comes back", "The disposition", "The warranty grade", "The passport of a defined row",
           "The report, section by section",
           "One table in, one report out: the judge's disposition of the claim, the grade of its warranty, and a "
           "section for every instrument the table called. A section that is not there was not called; one that "
           "is there says what that instrument found."),
    "ru": ("Что приходит в ответ", "Диспозиция", "Ступень гарантии", "Паспорт определённой строки",
           "Отчёт, раздел за разделом",
           "Таблица на входе, один отчёт на выходе: диспозиция утверждения от судьи, ступень его гарантии и раздел "
           "от каждого прибора, которого таблица позвала. Раздела нет — прибор не звали; раздел есть — он говорит, "
           "что прибор нашёл."),
}

DISP_HELP = {
    "EARNED": ("true under every reading of every occurrence of the dirty values: settled whatever they turn "
               "out to be",
               "истинно при каждом прочтении каждого вхождения грязных значений: решено, чем бы они ни "
               "оказались"),
    "UNEARNED, CLASSICALLY TRUE": ("not settled read by read, but true after every verification of the dirty values, to "
                         "either answer — provided each keeps one value until then; the judge names which",
                         "по прочтениям не решено, но истинно после любой проверки грязных значений, с любым "
                         "ответом, — если каждое держит одно значение до тех пор; судья называет какие"),
    "ON CREDIT": ("true as written now, and some verification would refute it",
                  "истинно как написано сейчас, и какая-то проверка его опровергнет"),
    "OPEN": ("not true as written, and the verifications disagree: not established",
             "не истинно как написано, и проверки расходятся: не установлено"),
    "UNSEARCHED": ("not established, and nothing checked says how the verifications stand: too many repeated "
                   "dirty values meet in one place for the exact pass, and the judge's own searcher found no "
                   "evidence either way within its limit; the value as written is still given",
                   "не установлено, и ничего проверенного не говорит, как стоят проверки: слишком много повторных "
                   "грязных значений сходится в одном месте для точного прохода, а собственный поисковик судьи "
                   "в своём пределе не нашёл свидетельства ни туда, ни сюда; значение как написано всё равно дано"),
    "UNEARNED, CLASSICALLY FALSE": ("the mirror of UNEARNED, CLASSICALLY TRUE: false after every verification",
                          "зеркало UNEARNED, CLASSICALLY TRUE: ложно после любой проверки"),
    "REFUTED": ("false under every reading of every occurrence: settled whatever the dirty values turn out to be",
                "ложно при каждом прочтении каждого вхождения: решено, чем бы ни оказались грязные значения"),
    "E": ("unjudgeable: the claim rests on a name with no subject (an absent row, or an interval written backwards); "
          "nothing to verify — repair the claim or withdraw it",
          "не судимо: утверждение опирается на имя без предмета (отсутствующая строка или интервал, записанный "
          "задом наперёд); проверять нечего — исправьте утверждение или снимите его"),
}

GRADE_HELP = {
    "hereditary": ("no verification of any of the dirty values, in any combination, changes the verdict",
                   "никакая проверка грязных значений, в любом сочетании, не меняет вердикт"),
    "sound": ("every full verification agrees with the verdict, but a partial one can change it on the way",
              "каждая полная проверка согласна с вердиктом, но частичная может изменить его по дороге"),
    "sound-or-better": ("every full verification agrees with the verdict; whether partial ones can change it was not "
                        "computed within the budget",
                        "каждая полная проверка согласна с вердиктом; могут ли его изменить частичные, в пределах "
                        "бюджета не вычислено"),
    "until-verification": ("some verification changes the verdict: it holds until then",
                           "какая-то проверка меняет вердикт: он держится до неё"),
    "undetermined": ("the grade could not be computed within the budget: said, not guessed",
                     "ступень не удалось вычислить в пределах бюджета: сказано, а не угадано"),
}

PASSPORT_HELP = {
    "GROUNDED": ("the grounding gives it a classical value: no passport is needed",
                 "обоснование даёт ей классическое значение: паспорт не нужен"),
    "INTRINSIC": ("not grounded, yet exactly one classical model exists: the value is forced, not chosen",
                  "не обосновано, но классическая модель ровно одна: значение вынуждено, а не выбрано"),
    "UNDERDETERMINED": ("two or more classical models: open until someone stipulates a value",
                        "две классические модели или больше: открыто, пока кто-то не установит значение"),
    "PARADOX": ("no classical model: the refusal is permanent, no act can lift it",
                "классической модели нет: отказ навсегда, никакой акт его не снимет"),
    "INPUT": ("a dirty input brought into the system: open until verified",
              "грязный вход, внесённый в систему: открыто до проверки"),
    "DOWNSTREAM": ("open because of the rows it reads; the culprits are named, and so are their values under which this row "
                   "would be a paradox, if there are any",
                   "открыта из-за строк, которые читает; виновники названы, и названы их значения, при которых сама эта "
                   "строка стала бы парадоксом, если такие есть"),
}

REPORT_HELP = {
    "judge": ("the claim judged as a whole: verdict (its value as written), disposition, grade, the dirty names "
              "it rests on, and why",
              "утверждение, судимое целиком: вердикт (значение как написано), диспозиция, ступень, грязные "
              "имена, на которых оно держится, и почему"),
    "judge.why": ("the reason in words, with what to verify", "причина словами и что проверить"),
    "judge.classical_safe": ("every statement the claim reads is verified, so the classical laws, the substitution of "
                             "equivalents and the excluded middle hold for it",
                             "каждое утверждение, которое читает утверждение, проверено, поэтому для него верны "
                             "классические законы, замена равносильных и исключённое третье"),
    "judge.credit": ("UNREDEEMABLE: the claim is on credit and rests on a row no act can lift - a paradox, a ground "
                     "refuted or expired, or a row marked 'no check possible any more' that no remaining check can get "
                     "around - so no later verification can redeem it",
                     "UNREDEEMABLE: утверждение в кредит и опирается на строку, которую никакой акт не снимет — "
                     "парадокс, опровергнутое или истекшее основание или строка «проверить уже нельзя», которую не "
                     "обойти никакой оставшейся проверкой, — поэтому никакая будущая проверка его не погасит"),
    "judge.unredeemable": ("the rows that make the claim unredeemable", "строки, из-за которых утверждение непогашаемо"),
    "judge.choice": ("rows that are a choice to make, not a fact to check, and the answer under each choice, the other rows "
                     "as marked (no answers are given past the cap on their number)",
                     "строки, которые выбирают, а не проверяют, и ответ при каждом выборе, остальные строки — как "
                     "помечены (при слишком большом числе таких строк ответы не даются)"),
    "judge.will": ("rows that are somebody's decision still to be made, with the owner of each; `powerless`: whatever is decided, the verdict "
                   "stands; `deeds`: what each way of deciding would settle; `promise`: the rows for which it is enough to be answered the same "
                   "every time, whatever the answer. No verdict moves",
                   "строки, которые кто-то ещё должен решить, и кто именно; `powerless`: что ни решат, вердикт стоит; `deeds`: что решит каждый "
                   "поступок; `promise`: строки, для которых достаточно каждый раз отвечать одинаково, каким бы ответ ни был. Вердикт от этого "
                   "не меняется"),
    "judge.stipulation": ("the claim rests on names defined through one another, and only a stipulation settles them: the "
                          "answer under each stipulation (at most 8 are listed); `breaks` names the rows a stipulation makes "
                          "a paradox",
                          "утверждение держится на именах, определённых друг через друга, и решить может только "
                          "соглашение: ответ при каждом соглашении (перечисляется не больше 8); `breaks` называет "
                          "строки, которые соглашение делает парадоксом"),
    "judge.search_not_proof": ("rows marked verified on a search that found nothing: read as dirty, since a "
                               "search proves no 'none'",
                               "строки, помеченные проверенными по поиску, который ничего не нашёл: читаются как "
                               "грязные, ведь поиск не доказывает «нет»"),
    "judge.chance": ("rows with a degree between 0 and 1: chance, which no document settles",
                     "строки со степенью между 0 и 1: случай, который не решит никакой документ"),
    "what_to_check": ("the smallest sets of checks after which the claim is EARNED, REFUTED, or settled either way "
                      "(SETTLED)",
                      "наименьшие наборы проверок, после которых утверждение EARNED, REFUTED или решено в любую "
                      "сторону (SETTLED)"),
    "inputs_from_result": ("looking back, only if `observed` is filled: the values each dirty input could have had, given "
                           "the claim's known result (pinned / narrowed / open), pairs of values that exclude each "
                           "other, and the outcome: RECOVERED, PARTLY RECOVERED, NARROWED, NO TRACE, CHANGED BETWEEN "
                           "READS, IMPOSSIBLE. `read_as` says it in words. `still_to_check` (for a fact seen) is the cheapest "
                           "order of checks after which every dirty input that a check can reach is known; `never_asked` need no check, they "
                           "are computed; `left_unknown` is what no check can settle; and the price without the result. Not a check: no status moves",
                           "взгляд назад, только если заполнено `observed`: какие значения мог иметь каждый грязный вход "
                           "при известном результате утверждения (pinned / narrowed / open), пары значений, которые "
                           "исключают друг друга, и итог: RECOVERED, PARTLY RECOVERED, NARROWED, NO TRACE, CHANGED "
                           "BETWEEN READS, IMPOSSIBLE. `read_as` говорит то же словами. `still_to_check` (для увиденного факта) - "
                           "самый дешёвый порядок проверок, после которого известен каждый грязный вход, который можно проверить; "
                           "`never_asked` проверять не надо, они вычисляются; `left_unknown` не решит никакая проверка; и цена "
                           "без известного результата. Это не "
                           "проверка: статусы не меняются"),
    "check_plan": ("the cheapest order of checks, each next one chosen by the last answer (given a cost of checking "
                   "on every dirty input; the optimum is a theorem, lean/ZPlan.lean)",
                   "самый дешёвый порядок проверок, где следующая выбирается по ответу предыдущей (если у каждого "
                   "грязного входа указана цена проверки; оптимальность — теорема, lean/ZPlan.lean)"),
    "passport": ("the defined rows that the grounding does not settle, by component, with their kind",
                 "определённые строки, которых обоснование не решает, по компонентам, с их видом"),
    "passport_rows": ("every defined row: what it holds and how it came out",
                      "каждая определённая строка: что она держит и чем кончилась"),
    "numeric": ("the claim read on the numeric floor: values and intervals with units, a disposition, its grade, and "
                "the next check",
                "утверждение на числовом этаже: значения и интервалы с единицами, диспозиция, её ступень и "
                "следующая проверка"),
    "numeric.verdict": ("the numeric claim's value as written", "значение числового утверждения как написано"),
    "numeric.grade": ("the numeric verdict's warranty grade", "ступень гарантии числового вердикта"),
    "numeric.unverified": ("the dirty rows the numbers rest on", "грязные строки, на которых стоят числа"),
    "numeric.comparisons": ("which comparison each internal atom nc1, nc2, … stands for",
                            "какое сравнение стоит за каждым внутренним атомом nc1, nc2, …"),
    "numeric.polarity": ("toward T / toward F: which way the verdict leans while it rides bounds that are unearned "
                         "and load-bearing (so it is held at ON CREDIT, in either direction)",
                         "toward T / toward F: куда клонится вердикт, пока он едет на незаработанных и несущих "
                         "границах (поэтому он держится на ON CREDIT, в любую сторону)"),
    "numeric.missing": ("for a question the table does not determine: the facts that would settle it",
                        "для вопроса, который таблица не определяет: факты, которые его решат"),
    "numeric.roots_left": ("roots of an asked quantity that are not lost, only waiting on a dirty row, and what "
                           "they turn on",
                           "корни искомой величины, которые не потеряны, а ждут грязной строки, и от чего они "
                           "зависят"),
    "numeric.implicit": ("one unknown defined implicitly: whether a solution exists and is unique in the region, and "
                         "how that was shown",
                         "одна неизвестная, заданная неявно: существует ли решение и единственно ли оно в области, и "
                         "как это показано"),
    "numeric.joint": ("open comparisons that share quantities, read together: the ways they cannot fall for any value "
                      "in the box, each struck out by a checked certificate (its rows and multipliers), the ways left, "
                      "and the bounds the verdict rides",
                      "открытые сравнения с общими величинами, прочитанные вместе: расклады, невозможные ни при каком "
                      "значении в ящике, каждый вычеркнут проверенным сертификатом (строки и множители), оставшиеся "
                      "расклады и границы, на которых стоит вердикт"),
    "numeric.joint_witnesses": ("too many shared comparisons to walk one by one, and the search found a point of the box "
                                "where the claim is true and a point where it is false: both points, so the claim "
                                "really can turn either way",
                                "общих сравнений слишком много, чтобы пройти их по одному, и поиск нашёл в ящике точку, "
                                "где утверждение верно, и точку, где неверно: обе точки, то есть утверждение и правда "
                                "может повернуться в обе стороны"),
    "numeric.joint_note": ("said when every way of the shared comparisons is struck out: the box itself is "
                           "contradictory, and nothing is concluded from it",
                           "говорится, когда вычеркнуты все расклады общих сравнений: противоречив сам ящик, и из него "
                           "ничего не выводится"),
    "numeric.system": ("several unknowns solved as a system: how many solutions, whether the list is complete, and "
                       "their certificates",
                       "несколько неизвестных, решённых как система: сколько решений, полон ли список и их "
                       "сертификаты"),
    "bounds": ("a bound over the whole box, checked by the kernel: CHECKED, FAILS (with a point), NOT FOUND or "
               "REFUSED (with the reason)",
               "граница на весь бокс, проверенная ядром: CHECKED, FAILS (с точкой), NOT FOUND или REFUSED (с "
               "причиной)"),
    "epoch": ("for each expiry event: the claim read before and after it, and whether the disposition survives",
              "для каждого события истечения: утверждение до и после него и переживает ли его диспозиция"),
    "ledger": ("the rows as entries on documents: each claim's disposition and assurance, a bracket per ground for "
               "what falls if that ground goes (from the book as declared to the book read strict: the blast "
               "radius), and the assumption every bracket rests on — that distinct ground names are distinct "
               "documents",
               "строки как записи на документах: диспозиция и надёжность каждого утверждения, вилка на каждое "
               "основание — что падёт, если оно уйдёт (от книги как объявлено до книги, прочитанной строго: "
               "радиус взрыва), и допущение, на котором стоит каждая вилка, — что разные имена оснований суть "
               "разные документы"),
    "receipt": ("the verdict's receipt: the claim, the rows that hold it, the verdict with its grade, the epoch, "
                "expiries, and a digest that binds them",
                "квитанция вердикта: утверждение, строки, которые его держат, вердикт со ступенью, эпоха, сроки и "
                "отпечаток, связывающий их"),
    "on_stipulation": ("names that earned their status on a ground the document declared as said, not shown",
                       "имена, заработавшие статус на основании, которое документ объявил сказанным, а не "
                       "предъявленным"),
    "demoted_grounds": ("rows that claimed a ground outside the admissible list and were read as dirty",
                        "строки с основанием вне списка допустимых, прочитанные как грязные"),
    "sets": ("the sets: each set's earned members and non-members, a passport for every undecided cell, and the "
             "claims over the whole universe",
             "множества: заработанные члены и не-члены каждого, паспорт для каждой нерешённой клетки и утверждения "
             "обо всём универсуме"),
    "degree": ("the claim's degree: the least and greatest probability that it is true, each end proved; with a "
               "threshold, the disposition against it",
               "степень утверждения: наименьшая и наибольшая вероятность, что оно истинно, каждый конец доказан; с "
               "порогом — диспозиция относительно него"),
}

REPORT_ORDER = ["judge", "judge.why", "judge.classical_safe", "judge.credit", "judge.unredeemable",
                "judge.search_not_proof", "judge.chance", "judge.choice", "judge.will", "judge.stipulation", "what_to_check", "check_plan", "inputs_from_result", "passport", "passport_rows",
                "numeric", "numeric.verdict", "numeric.grade", "numeric.unverified", "numeric.comparisons",
                "numeric.polarity", "numeric.missing", "numeric.roots_left", "numeric.joint", "numeric.joint_witnesses", "numeric.joint_note", "numeric.implicit",
                "numeric.system", "bounds", "epoch", "ledger", "receipt", "on_stipulation", "demoted_grounds", "sets", "degree"]


def render_output(lang="en"):
    """The 'what comes back' part of the page, from the source and the tables above."""
    h = OUT_HEAD.get(lang) or OUT_HEAD["en"]
    parts = [f"<h2>{_esc(h[0])}</h2><p>{_esc(h[5])}</p>"]
    order = [d for d in ztljudge.DISPOSITIONS]
    for title, keys, table in ((h[1], order, DISP_HELP),
                               (h[2], sorted(grades_in_source(), key=list(GRADE_HELP).index), GRADE_HELP),
                               (h[3], sorted(passport_kinds_in_source(), key=list(PASSPORT_HELP).index),
                                PASSPORT_HELP)):
        parts.append(f"<h3>{_esc(title)}</h3><table>")
        for k in keys:
            parts.append(f"<tr><td><code>{_esc(k)}</code></td><td>{_esc(pick(table[k], lang))}</td></tr>")
        parts.append("</table>")
    have = report_fields_in_source()
    parts.append(f"<h3>{_esc(h[4])}</h3><table>")
    for k in [k for k in REPORT_ORDER if k in have]:
        parts.append(f"<tr><td><code>{_esc(k)}</code></td><td>{_esc(pick(REPORT_HELP[k], lang))}</td></tr>")
    parts.append("</table>")
    return "\n".join(parts)


def output_drift():
    """(missing, stale, other_tree): what the source produces and the page cannot explain (RED), what the page
    explains and the shared core no longer produces (RED), and report entries written for the other tree (a note)."""
    missing = ((dispositions_in_source() - set(DISP_HELP)) | (grades_in_source() - set(GRADE_HELP))
               | (passport_kinds_in_source() - set(PASSPORT_HELP))
               | (report_fields_in_source() - set(REPORT_HELP)) | (set(REPORT_HELP) - set(REPORT_ORDER)))
    stale = ((set(DISP_HELP) - dispositions_in_source()) | (set(GRADE_HELP) - grades_in_source())
             | (set(PASSPORT_HELP) - passport_kinds_in_source()))
    other = set(REPORT_HELP) - report_fields_in_source()
    return missing, stale, other


def page():
    """One file, every language, switched in the browser.

    Built for two and now built from the list, which is the same move as the
    spec's: a language is data. Each block carries its own `dir`, so Hebrew
    turns the page round without a second stylesheet, and a language with no
    prose yet renders its English rather than an empty page."""
    body = "".join(
        f"<div class='lang' id='{code}' dir='{'rtl' if code in zfl.RTL else 'ltr'}'"
        f"{'' if code == 'en' else ' hidden'}>" + render(code) + "</div>"
        for code, *_rest in zfl.LANGS)
    # `c, n, *_` and not `c, n`: this row grew a third field once already
    # and a fixed-width unpack turned the whole page into a traceback. Read
    # what you need, let the row grow.
    nav = " · ".join(f"<a href='?l={c}' onclick=\"return t('{c}')\">{n}</a>"
                     for c, n, *_ in zfl.LANGS)
    codes = ",".join(f"'{c}'" for c, *_ in zfl.LANGS)
    return f"""<!doctype html><meta charset="utf-8">
<title>ZFL</title>
<style>
 body {{ font: 15px/1.5 Georgia, serif; max-width: 52em; margin: 3em auto;
        padding: 0 1em; color: #111; }}
 table {{ border-collapse: collapse; width: 100%; margin: 1em 0; }}
 th, td {{ border: 1px solid #bbb; padding: 5px 8px; text-align: left;
          vertical-align: top; font-size: 14px; }}
 th {{ background: #eee; }} tr.adv td {{ color: #666; }}
 code {{ background: #f4f4f4; padding: 1px 4px; }}
 [dir=rtl] th, [dir=rtl] td {{ text-align: right; }}
 nav {{ float: right; font-size: 13px; }}
</style>
<nav>{nav}</nav>
{body}
<script>
// ?l=xx opens the page already in that language, so a link can be handed to
// somebody in their own. Switching also rewrites the address bar, so
// whatever you are reading is what you copy.
const LANGS = [{codes}];
function t(l) {{
  if (!LANGS.includes(l)) l = 'en';
  for (const d of document.querySelectorAll('.lang')) d.hidden = d.id !== l;
  document.documentElement.lang = l;
  document.documentElement.dir = document.getElementById(l).dir;
  history.replaceState(null, '', '?l=' + l);
  return false;
}}
t(new URLSearchParams(location.search).get('l') || 'en');
</script>"""


def main():
    missing = ((codes_in_source() - set(CODE_HELP))
               | (set(operators()) - set(OP_HELP))
               | (set(column_examples("value")) - set(VALUE_HELP))
               | (set(arithmetic()) - set(ARITH_HELP)))
    stale = ((set(CODE_HELP) - codes_in_source())
             | (set(OP_HELP) - set(operators()))
             | (set(VALUE_HELP) - set(column_examples("value")))
             | (set(ARITH_HELP) - set(arithmetic())))
    print(f"codes raised by the validator: {len(codes_in_source())}")
    if missing or stale:
        print(f"  RED — undocumented: {sorted(missing)}")
        print(f"        documented but never raised: {sorted(stale)}")
        return 1
    print("  every code the validator raises is documented, and no more")
    out_missing, out_stale, out_other = output_drift()
    if out_missing or out_stale:
        print(f"  RED — output undocumented: {sorted(out_missing)}")
        print(f"        output documented but never produced: {sorted(out_stale)}")
        return 1
    print(f"  every disposition, grade, passport kind and report section is documented"
          + (f" (written for the other tree, not shown here: {sorted(out_other)})" if out_other else ""))
    if "--check" in sys.argv:
        print("ZFL DOC GREEN — the page and the language agree")
        return 0
    # The HTML reference page is a studio artifact; write it only where a
    # static/ directory exists (the ztlstudio repo). In the ZTL repo the
    # language check above is what matters, and it has already passed.
    if os.path.isdir(os.path.dirname(OUT)):
        open(OUT, "w", encoding="utf-8").write(page())
        print(f"  written: {OUT}  ({os.path.getsize(OUT)} bytes)")
    else:
        print(f"  (no {os.path.dirname(OUT)}/ here — the studio repo owns the page)")
    print("ZFL DOC GREEN — the page and the language agree")
    return 0


if __name__ == "__main__":
    sys.exit(main())
