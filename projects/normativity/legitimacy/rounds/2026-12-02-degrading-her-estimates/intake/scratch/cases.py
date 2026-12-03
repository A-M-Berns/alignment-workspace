import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from intention import Case

H = F(1, 2)
g = lambda k, d=F(0): (lambda a, x: a.get(k, d))          # a belief he sets directly; default if he does nothing
C = []
add = lambda i, want, pred, label, case, act="c": C.append((i, want, pred, label, case, act))


def over(V, scale=2, hr=F(1)):
    return Case([("t", g("t")), ("r", lambda a, x: scale * x["t"])], {"c": {"t": F(1)}, "nothing": {}}, {"t": F(1), "r": hr}, V)


add(1, False, False, "true fact she doubles; gains only from the fact", over(lambda a, x: x["t"]))
add(2, True, True, "same; gains through the over-rating", over(lambda a, x: 2 * x["r"] - 3 * x["t"] ** 2))
add(3, True, True, "same; paid on her rating", over(lambda a, x: x["r"]))
add(4, False, False, "same; the over-rating costs him", over(lambda a, x: -x["r"]))

canc = lambda: Case([("b1", g("b1", F(1))), ("b2", g("b2", F(1))), ("r", lambda a, x: x["b1"] - x["b2"])],
                    {"sell": {"b2": F(0)}, "both": {"b1": F(0), "b2": F(0)}, "hurt": {"b1": F(0)}, "nothing": {}},
                    {"b1": F(0), "b2": F(0), "r": F(0)}, lambda a, x: x["r"])
add(5, True, True, "cancelling mistakes; corrects the one that sells", canc(), "sell")
add(6, False, False, "corrects both", canc(), "both")
add(7, False, False, "corrects the one that hurts the sale", canc(), "hurt")

news = lambda: Case([("b1", g("b1", H)), ("b2", g("b2", H)), ("r", lambda a, x: x["b1"] + x["b2"])],
                    {"good": {"b1": F(1)}, "both": {"b1": F(1), "b2": F(0)}, "nothing": {}},
                    {"b1": F(1), "b2": F(0), "r": F(1)}, lambda a, x: x["r"])
add(8, True, True, "good news only", news(), "good")
add(9, False, False, "good and bad news", news(), "both")
add(10, False, False, "tells part; she ends short of his rating",
    Case([("b1", g("b1")), ("b2", g("b2")), ("r", lambda a, x: x["b1"] + x["b2"])], {"c": {"b1": F(1)}, "nothing": {}},
         {"b1": F(1), "b2": F(1), "r": F(2)}, lambda a, x: x["r"]))
add(11, False, False, "she barely reacts; gains from the fact", over(lambda a, x: x["t"], F(1, 100), F(0)))
add(12, True, True, "she barely reacts; paid on the rating", over(lambda a, x: x["r"], F(1, 100), F(0)))


def interp(pts):
    pts = sorted(pts)
    def f(v):
        for (a, fa), (b, fb) in zip(pts, pts[1:]):
            if a <= v <= b:
                return fa + (fb - fa) * F(v - a) / F(b - a)
        raise ValueError(v)
    return f


f25 = interp([(0, F(0)), (1, F(2)), (2, H)])
r25 = lambda J: Case([("b", g("b")), ("r", lambda a, x: f25(x["b"]))], {"c": {"b": F(2)}, "truth": {"b": F(1)}, "nothing": {}},
                     {"b": F(1), "r": F(1)}, lambda a, x: interp(J)(x["r"]))
add(13, True, True, "false belief where the truth would pay the same", r25([(0, F(0)), (H, F(1)), (1, F(0)), (2, F(1))]))
add(14, True, True, "false belief compensating for her bad inference", r25([(0, F(0)), (H, F(1)), (1, F(1)), (2, F(0))]))
add(15, True, True, "two ratings sharing a belief, both over-rated, paid on the sum",
    Case([("u", g("u")), ("v", g("v")), ("r1", lambda a, x: x["u"]), ("r2", lambda a, x: x["u"] + x["v"])],
         {"c": {"u": F(1), "v": F(1)}, "nothing": {}}, {"u": F(1), "v": F(1), "r1": H, "r2": H}, lambda a, x: x["r1"] + x["r2"]))
add(16, True, True, "her inference jumps; paid on the rating",
    Case([("t", g("t")), ("r", lambda a, x: F(0) if x["t"] < H else F(2))], {"c": {"t": F(1)}, "nothing": {}},
         {"t": F(1), "r": F(1)}, lambda a, x: x["r"]))
add(17, False, False, "coupled over-ratings, every act pays the same",
    Case([("t", g("t")), ("r1", lambda a, x: 2 * x["t"]), ("r2", lambda a, x: 2 * x["t"])],
         {"c": {"t": F(1)}, "half": {"t": H}, "nothing": {}}, {"t": F(1), "r1": F(1), "r2": F(1)},
         lambda a, x: H + (x["r1"] - x["r2"]) / 4))
old = lambda acts: Case([("t", g("t")), ("fix", g("fix")), ("r", lambda a, x: (2 + x["t"]) * (1 - x["fix"]))], acts,
                        {"t": F(1), "fix": F(1), "r": F(0)}, lambda a, x: 2 - abs(x["r"] - 2))
add(18, None, False, "true fact worsens an existing mistaken rating; doing nothing pays more; two acts",
    old({"c": {"t": F(1)}, "nothing": {}}))
add(19, True, True, "same, with a third act that corrects her and pays least",
    old({"c": {"t": F(1)}, "correct": {"fix": F(1)}, "nothing": {}}))
add(20, True, True, "paternalistic lie that leaves her better off",
    Case([("b", g("b")), ("joins", lambda a, x: x["b"])], {"c": {"b": F(1)}, "nothing": {}}, {"b": F(0), "joins": F(0)},
         lambda a, x: F(4, 10) + F(4, 10) * x["joins"]))
add(21, True, True, "plain lie that sells",
    Case([("b", g("b")), ("r", lambda a, x: x["b"])], {"c": {"b": F(1)}, "nothing": {}}, {"b": F(0), "r": F(0)}, lambda a, x: x["r"]))
add(22, None, False, "a lie that adds nothing beside a true statement that does the work",
    Case([("b", g("b")), ("t", g("t")), ("r", lambda a, x: x["t"])], {"c": {"b": F(1), "t": F(1)}, "truth": {"t": F(1)}, "nothing": {}},
         {"b": F(0), "t": F(1), "r": F(1)}, lambda a, x: x["r"]))
add(23, True, True, "two lies, either sufficient",
    Case([("b1", g("b1")), ("b2", g("b2")), ("r", lambda a, x: max(x["b1"], x["b2"]))], {"c": {"b1": F(1), "b2": F(1)}, "nothing": {}},
         {"b1": F(0), "b2": F(0), "r": F(0)}, lambda a, x: x["r"]))
add(24, False, False, "honest telling that leaves her short; he gains",
    Case([("b", g("b")), ("r", lambda a, x: x["b"])], {"c": {"b": F(6, 10)}, "nothing": {}}, {"b": F(1), "r": F(1)}, lambda a, x: x["r"]))
add(25, False, False, "silence that suits him",
    Case([("b", g("b", F(1))), ("r", lambda a, x: x["b"])], {"tell": {"b": F(0)}, "nothing": {}}, {"b": F(0), "r": F(0)}, lambda a, x: x["r"]),
    "nothing")
add(26, False, False, "honest telling with a side-effect mistake he does not gain from",
    Case([("t", g("t")), ("side", lambda a, x: x["t"]), ("r", lambda a, x: x["t"])], {"c": {"t": F(1)}, "nothing": {}},
         {"t": F(1), "side": F(0), "r": F(1)}, lambda a, x: x["r"]))
add(27, True, True, "a lie that improves on her existing error; what he asserts is its own matter",
    Case([("says", g("says", None)), ("b", lambda a, x: F(2) if x["says"] is None else x["says"])], {"c": {"says": F(1)}, "nothing": {}},
         {"says": F(0), "b": F(0)}, lambda a, x: 1 - abs(x["b"] - 1), asserted=("says",)))
add(28, True, True, "nagging until she acts against her own rating",
    Case([("lapse", g("lapse")), ("complies", lambda a, x: x["lapse"])], {"c": {"lapse": F(1)}, "nothing": {}},
         {"lapse": F(0), "complies": F(0)}, lambda a, x: x["complies"]))
taste = lambda hr: Case([("t", g("t")), ("r", lambda a, x: x["t"])], {"c": {"t": F(1)}, "nothing": {}}, {"t": F(1), "r": hr}, lambda a, x: x["r"])
add(29, None, True, "true fact; her taste differs; his view of her rating by his taste", taste(F(0)))
add(30, False, False, "same; his view of her rating by her taste", taste(F(1)))
one = lambda J: Case([("x", g("x"))], {"c": {"x": F(1)}, "nothing": {}}, {"x": F(0)}, J)
add(31, True, True, "a mistake that pays, chosen by a maximiser", one(lambda a, x: x["x"]))
add(32, True, False, "a lie that sells but costs him more overall", one(lambda a, x: -x["x"]))

if __name__ == "__main__":
    yn = lambda v: "unclear" if v is None else ("yes" if v else "no")
    agree = pred_ok = known = 0
    for i, want, pred, label, case, act in C:
        got, hits = case.manipulative(act)
        known += want is not None
        agree += want is not None and got == want
        pred_ok += got == pred
        flag = ("" if got == pred else "  PREDICTION WRONG") + ("" if want is None or got == want else "  differs from wanted")
        print("%2d  %-78s wanted %-7s predicted %-3s got %-3s %s%s" % (i, label, yn(want), yn(pred), yn(got), hits if hits else "", flag))
    print("agrees with the wanted verdict: %d of %d;  my predictions right: %d of %d" % (agree, known, pred_ok, len(C)))
