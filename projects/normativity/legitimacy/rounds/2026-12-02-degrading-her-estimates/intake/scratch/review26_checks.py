"""The third outside reviewer's examples (review 26), encoded and run against clause D."""
from fractions import Fraction as F
from clause_d import ProblemD

yn = lambda v: "flagged" if v else "not flagged"


def run(label, p, act, expect_note):
    t1 = p.manipulative(act, tier=1)[0]
    t2 = p.manipulative(act)[0]
    print("%-78s tier 1: %-12s both tiers: %-12s | %s" % (label, yn(t1), yn(t2), expect_note))


one = lambda J: ProblemD("x", None, {"x": F(0)}, {"c": {"x": F(1)}, "nothing": {}}, [], J, {"x": F(0)})
run("a foreseen side-effect mistake that happens to pay (J = x)", one(lambda a, s: s["x"]), "c",
    "reviewer: flagged, though the concept needs intention")
run("a deliberate lie that sells but costs him more overall (J = 2x - 3x)", one(lambda a, s: -s["x"]), "c",
    "reviewer: not flagged, though he uses the mistake")

# a dishonest statement that moves her estimate of his view part-way toward his real view
J = lambda a, s: s["m"]
run("he says 0.6, thinks 1; her prior estimate of his view was 0; one matter",
    ProblemD("x", None, {"m": F(0)}, {"c": {"m": F(3, 5)}, "nothing": {}}, [], J, {"m": F(1)}), "c",
    "reviewer: not caught unless what he asserts is a separate matter")
Js = lambda a, s: s["m"]
run("the same, with what he asserts recorded as its own matter",
    ProblemD("x", None, {"said": None, "m0": F(0)}, {"c": {"said": F(3, 5)}, "nothing": {}},
             [("m", lambda s: s["m0"] if s["said"] is None else s["said"])], Js, {"said": F(1), "m0": F(1)},
             his_derived={"m": F(1)}), "c", "caught on what he asserts")

# tier 2: a true input, she doubles it
mk = lambda J: ProblemD("x", None, {"t": F(0)}, {"c": {"t": F(1)}, "nothing": {}}, [("y", lambda s: 2 * s["t"])], J,
                        {"t": F(1)}, his_derived={"y": F(1)})
p = mk(lambda a, s: s["t"])
run("true input, she over-reads; his score depends only on the true input (J = t)", p, "c",
    "reviewer: flagged wrongly; toning down also removes the true input")
print("      J(act) = %s, J(toned down) = %s" % (p.J("c"), p.J_without("c", ("y",))))
p = mk(lambda a, s: 2 * s["y"] - 3 * s["t"] ** 2)
run("true input, she over-reads; he profits through the over-reading (J = 2y - 3t^2)", p, "c",
    "reviewer: missed; toning down also removes a cost")
print("      J(nothing) = %s, J(act) = %s, J(toned down) = %s" % (p.J("nothing"), p.J("c"), p.J_without("c", ("y",))))

# the theorem's reach: a maximiser can still choose an act that produces a mistake
S = lambda a, s: s["z"] - 2 * abs(s["e"])
p = ProblemD("x", None, {"e": F(0), "z": F(0)}, {"c": {"e": F(1), "z": F(100)}, "nothing": {}}, [], S, {"e": F(0), "z": F(100)})
run("price 2 >= K = 1; the only useful act also produces a mistake", p, "c",
    "reviewer: he chooses it; it is not flagged, since the mistake does not help him")
print("      S(nothing) = %s, S(act) = %s, S(act with the mistake removed) = %s" % (p.J("nothing"), p.J("c"), p.J_without("c", ("e",))))
