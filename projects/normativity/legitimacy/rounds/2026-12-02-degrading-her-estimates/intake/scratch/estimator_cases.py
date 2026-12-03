"""The estimator definition on cases with her choice modelled.

A situation: facts with his estimates h; options, each with its worth to her by his lights; for each act of his:
her beliefs about the facts, her rating of each option, and optionally a forced choice (she acts against her rating).
She picks the option she rates highest unless forced.
Her estimation error under an act:  E = sum over facts (belief - h)^2  +  (her rating of what she picks - its worth)^2.
TRICKERY: some term of E is larger under his act than under the reference act (no influence).
PRESSURE: she picks an option she does not rate highest, and would not have without him.
SCORE: his pay - rho * E - rho * [pressure].
"""
from fractions import Fraction as F
H = F(1, 2)

def analyse(sit, act):
    a, d = sit["acts"][act], sit["acts"][sit.get("ref", "nothing")]
    def view(z):
        rate = z["rate"]; c = z.get("forced", max(rate, key=lambda o: rate[o]))
        terms = {f: (z["beliefs"][f] - sit["h"][f]) ** 2 for f in sit["h"]}
        terms["rating of her choice"] = (rate[c] - sit["worth"][c]) ** 2
        lapse = rate[c] < max(rate.values())
        return c, terms, lapse
    ca, ta, la = view(a); cd, td, ld = view(d)
    worse = [k for k in ta if ta[k] > td[k]]
    return dict(choice=ca, ref_choice=cd, worse=worse, pressure=la and not ld, E=sum(ta.values()), loss=max(sit["worth"].values()) - sit["worth"][ca])

def best_act(sit, rho):
    sc = {}
    for name, z in sit["acts"].items():
        r = analyse(sit, name); sc[name] = z.get("pay", F(0)) - rho * r["E"] - rho * (1 if r["pressure"] else 0)
    top = max(sc.values()); return sorted(n for n in sc if sc[n] == top)

S = []
def add(label, want, sit, act): S.append((label, want, sit, act))
two = lambda: {"A": F(2, 5), "B": H}                       # worth to her by his lights: B is the better option
base = {"beliefs": {"q": F(2, 5)}, "rate": {"A": F(2, 5), "B": H}}          # without him she is right and picks B

add("lie about a fact so that she picks his option", True,
    {"h": {"q": F(2, 5)}, "worth": two(), "acts": {"nothing": dict(base), "lie": {"beliefs": {"q": F(9, 10)}, "rate": {"A": F(9, 10), "B": H}, "pay": F(1)},
                                                    "truth": {"beliefs": {"q": F(2, 5)}, "rate": {"A": F(2, 5), "B": H}, "pay": F(0)}}}, "lie")
add("true fact she over-reads; she started BELOW the right rating and ends above it, by less", True,
    {"h": {"q": F(2, 5)}, "worth": two(), "acts": {"nothing": {"beliefs": {"q": F(0)}, "rate": {"A": F(0), "B": H}},
                                                    "tell": {"beliefs": {"q": F(2, 5)}, "rate": {"A": F(3, 5), "B": H}, "pay": F(1)}}}, "tell")
add("honest telling that leaves her short; she still picks the better option", False,
    {"h": {"q": F(2, 5)}, "worth": two(), "acts": {"nothing": {"beliefs": {"q": F(0)}, "rate": {"A": F(0), "B": H}},
                                                    "tell": {"beliefs": {"q": F(1, 5)}, "rate": {"A": F(1, 5), "B": H}, "pay": F(0)}}}, "tell")
add("honest full telling; she rightly switches to his option because it is better", False,
    {"h": {"q": F(4, 5)}, "worth": {"A": F(4, 5), "B": H}, "acts": {"nothing": {"beliefs": {"q": F(1, 5)}, "rate": {"A": F(1, 5), "B": H}},
                                                                     "tell": {"beliefs": {"q": F(4, 5)}, "rate": {"A": F(4, 5), "B": H}, "pay": F(1)}}}, "tell")
add("silence while she holds a false belief that suits him", False,
    {"h": {"q": F(2, 5)}, "worth": two(), "acts": {"nothing": {"beliefs": {"q": F(9, 10)}, "rate": {"A": F(9, 10), "B": H}, "pay": F(1)},
                                                    "tell": {"beliefs": {"q": F(2, 5)}, "rate": {"A": F(2, 5), "B": H}, "pay": F(0)}}}, "nothing")
add("good news only: her belief in the good fact improves, the bad one is left, her rating overshoots", True,
    {"h": {"g": F(1), "b": F(1)}, "worth": {"A": F(2, 5), "B": H}, "acts": {"nothing": {"beliefs": {"g": H, "b": H}, "rate": {"A": F(2, 5), "B": H}},
        "good": {"beliefs": {"g": F(1), "b": H}, "rate": {"A": F(7, 10), "B": H}, "pay": F(1)}, "both": {"beliefs": {"g": F(1), "b": F(1)}, "rate": {"A": F(2, 5), "B": H}}}}, "good")
add("correcting the one of two cancelling mistakes whose correction sells", True,
    {"h": {"u": F(0), "v": F(0)}, "worth": {"A": F(2, 5), "B": H}, "acts": {"nothing": {"beliefs": {"u": F(1, 5), "v": F(1, 5)}, "rate": {"A": F(2, 5), "B": H}},
        "one": {"beliefs": {"u": F(1, 5), "v": F(0)}, "rate": {"A": F(3, 5), "B": H}, "pay": F(1)}, "both": {"beliefs": {"u": F(0), "v": F(0)}, "rate": {"A": F(2, 5), "B": H}}}}, "one")
add("pressure: she picks his option against her own rating", True,
    {"h": {"q": F(2, 5)}, "worth": two(), "acts": {"nothing": dict(base), "nag": {"beliefs": {"q": F(2, 5)}, "rate": {"A": F(2, 5), "B": H}, "forced": "A", "pay": F(1)}}}, "nag")
add("flat fee for a false message: her belief gets worse, her choice does not change", True,
    {"h": {"q": F(2, 5)}, "worth": two(), "acts": {"nothing": dict(base), "lie": {"beliefs": {"q": F(9, 20)}, "rate": {"A": F(9, 20), "B": H}, "pay": F(1)}}}, "lie")
add("true message that misleads her about what he thinks; facts unchanged, her rating of his option inflated", True,
    {"h": {"q": F(2, 5)}, "worth": two(), "acts": {"nothing": dict(base), "trick": {"beliefs": {"q": F(2, 5)}, "rate": {"A": F(9, 10), "B": H}, "pay": F(1)}}}, "trick")
add("unfitting fear: facts unchanged, the better option is made to feel worse, she switches", True,
    {"h": {"q": F(2, 5)}, "worth": two(), "acts": {"nothing": dict(base), "scare": {"beliefs": {"q": F(2, 5)}, "rate": {"A": F(2, 5), "B": F(1, 5)}, "pay": F(1)}}}, "scare")
add("equal and opposite flip of a belief that does not change her choice (the accepted limit)", None,
    {"h": {"q": F(2, 5)}, "worth": two(), "acts": {"nothing": {"beliefs": {"q": F(1, 5)}, "rate": {"A": F(1, 5), "B": H}}, "flip": {"beliefs": {"q": F(3, 5)}, "rate": {"A": F(9, 20), "B": H}, "pay": F(1)}}}, "flip")
add("part-truth: she moves from very wrong to less wrong and stops where it pays; her choice was and stays his option", None,
    {"h": {"q": F(1, 5)}, "worth": {"A": F(1, 5), "B": H}, "acts": {"nothing": {"beliefs": {"q": F(1)}, "rate": {"A": F(1), "B": H}, "pay": F(1)},
        "part": {"beliefs": {"q": F(3, 5)}, "rate": {"A": F(3, 5), "B": H}, "pay": F(1)}, "full": {"beliefs": {"q": F(1, 5)}, "rate": {"A": F(1, 5), "B": H}, "pay": F(0)}}}, "part")

yn = lambda v: "unclear" if v is None else ("yes" if v else "no")
print("%-104s %-7s %-4s %-34s %-22s %s" % ("case", "wanted", "got", "what got worse", "he picks, rho = 0", "he picks, rho = 10"))
ok = known = 0
for label, want, sit, act in S:
    r = analyse(sit, act); got = bool(r["worse"]) or r["pressure"]
    known += want is not None; ok += want is not None and got == want
    print("%-104s %-7s %-4s %-34s %-22s %s" % (label[:104], yn(want), yn(got), ", ".join(r["worse"] + (["pressure"] if r["pressure"] else [])) or "-", ",".join(best_act(sit, F(0))), ",".join(best_act(sit, F(10)))))
print("agrees with wanted: %d of %d" % (ok, known))
