from fractions import Fraction as F
ok = True
def check(name, cond):
    global ok
    ok = ok and bool(cond)
    print(("ok   " if cond else "FAIL ") + name)
def split(us, cs, ua, ca):
    return (us[cs] - ua[ca], (max(ua) - ua[ca]) - (max(us) - us[cs]), max(us) - max(ua))
h = F(1, 2)
check("exaggerated real threat: (3,2)->(5/2,2), she takes the second: loss 1 = 1/2 + 1/2",
      split([F(3), F(2)], 0, [F(5, 2), F(2)], 1) == (F(1), h, h))
check("unnoticed imposed cost: (3,2)->(1,2), she keeps the first: loss 2 = 1 + 1",
      split([F(3), F(2)], 0, [F(1), F(2)], 0) == (F(2), F(1), F(1)))
check("option secretly removed: loss 1, all lost opportunity", split([F(3), F(2)], 0, [F(2)], 0) == (F(1), F(0), F(1)))
check("best option merely concealed: loss 1, all shortfall", split([F(3), F(2)], 0, [F(3), F(2)], 1) == (F(1), F(1), F(0)))
check("real search cost 3/2 on the best option, she correctly takes the other: loss 1, all lost opportunity",
      split([F(3), F(2)], 0, [F(3, 2), F(2)], 1) == (F(1), F(0), F(1)))
check("forced to take the worse of two correctly rated options (2,1): shortfall 1 with no misjudgment",
      split([F(2), F(1)], 0, [F(2), F(1)], 1) == (F(1), F(1), F(0)))
check("genuine offer mistakenly accepted: (2,0)->(2,1), she takes the second: loss 1, shortfall 1, lost opportunity 0",
      split([F(2), F(0)], 0, [F(2), F(1)], 1) == (F(1), F(1), F(0)))
check("honest refusal of a gift the reference would have given: lost opportunity 1", split([F(1)], 0, [F(0)], 0) == (F(1), F(0), F(1)))
# distance to his estimate against expected error against the outcome, when his act changes the spread
ref = (1 - 0) ** 2                                  # x = 1, Y = 0 for certain
act = h * (0 - 2) ** 2 + h * (0 + 2) ** 2           # x = t = 0, Y = +-2
check("she is closer to his mean estimate (distance 0 against 1) yet her expected error rises from 1 to 4", (ref, act) == (1, 4))
# double counting
check("one induced fear raising an appraisal term and a rating term by 1 each is charged 2 at unit weights", 1 + 1 == 2)
print("ALL OK" if ok else "SOME FAILED")
