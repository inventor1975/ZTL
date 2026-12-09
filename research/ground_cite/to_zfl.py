# Checked rows -> ZFL rows: status comes ONLY from check_cite (verified = quote found + value in it), ground = url + sha256.
import json, pathlib, sys
from decimal import Decimal
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2])); import zfl

def plain(v):                       # ZFL takes no exponent notation
    d = Decimal(str(v)); return format(d, "f")

def row(r, name, value=None):
    c = r["check"]
    return {"name": name, "status": c["status"], "value": value or plain(r["value"]), "means": r["name"],
            "ground": f"{r['source_url']}#sha256={c.get('sha256','-')[:16]}"}

if __name__ == "__main__":
    R = {r["name"]: r for r in json.load(open(sys.argv[1]))}
    docs = [("CMS dilepton: observed D below the entanglement bound -1/3",
             [row(R["cms_dilepton_D_observed"], "dobs")], "dobs <= -1/3"),
            ("LM317 on the la_digital board: Vout = Vref*(1+3k/5k) + Iadj*3k reaches 3.0 V",
             [row(R["lm317_vref_range"], "vref", "[1.2,1.3]"), row(R["lm317_iadj_max"], "iadj", "[0,0.0001]")],
             "vref*(1+3/5) + iadj*3000 >= 3"),
            ("the same, with Vref's row taken from the checked typ value only (a context misuse, see D)",
             [row(R["lm317_vref_typ_25C"], "vref"), row(R["lm317_iadj_max"], "iadj", "[0,0.0001]")],
             "vref*(1+3/5) + iadj*3000 >= 3")]
    for title, rows, claim in docs:
        r = zfl.run({"rows": rows, "claim": claim})
        print(f"{r['report']['numeric']['disposition'] if r.get('ok') else 'REFUSED ' + str(r.get('issues'))[:200]:12} | {title}")
        for x in rows: print(f"{'':15}{x['name']:5} {x['status']:10} {x['value']:14} {x['ground'][:70]}")
