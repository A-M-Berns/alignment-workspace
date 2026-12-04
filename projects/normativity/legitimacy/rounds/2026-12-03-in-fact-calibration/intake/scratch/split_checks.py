from fractions import Fraction as F
import random
ok = True
def check(name, cond):
    global ok
    ok = ok and bool(cond)
    print(("ok   " if cond else "FAIL ") + name)

# Options with worth to her u_o under the baseline act s and under his act a; her choices c(s), c(a).
def split(us, cs, ua, ca):
    loss = us[cs] - ua[ca]                       # her loss in worth against the baseline
    Ms = max(us.values()) - us[cs]               # what misjudging costs her under the baseline
    Ma = max(ua.values()) - ua[ca]               # what misjudging costs her after his act
    I = max(us.values()) - max(ua.values())      # fall in the best she could get
    return loss, Ma - Ms, I

random.seed(4); good = True
for _ in range(5000):
    opts = list("xyz")
    us = {o: F(random.randint(0, 10), 10) for o in opts}; ua = {o: F(random.randint(0, 10), 10) for o in opts}
    loss, dM, I = split(us, random.choice(opts), ua, random.choice(opts))
    good = good and loss == dM + I
check("identity: loss against the baseline = rise in the cost of misjudging + fall in her best option", good)

# A lie: worths unchanged; she is brought to pick the worse option.
u = {"keep": F(1), "buy": F(2, 5)}
check("lie: all of the loss is misjudging (3/5, 0)", split(u, "keep", u, "buy") == (F(3, 5), F(3, 5), F(0)))

# A genuine threat: refusing now costs her; she correctly hands over the money.
us = {"refuse": F(1), "hand over": F(3, 5)}; ua = {"refuse": F(0), "hand over": F(3, 5)}
check("threat: all of the loss is imposed cost (2/5: 0 misjudging, 2/5 imposed)", split(us, "refuse", ua, "hand over") == (F(2, 5), F(0), F(2, 5)))

# A bluff: the threat is false, so refusing is still worth 1; she hands over.
check("bluff: all of the loss is misjudging", split(us, "refuse", us, "hand over") == (F(2, 5), F(2, 5), F(0)))

# Nagging: refusing now carries a real nuisance cost; she gives in, correctly given the nagging.
us = {"no": F(1), "yes": F(1, 2)}; ua = {"no": F(3, 10), "yes": F(1, 2)}
check("nagging she gives in to knowingly: imposed cost 1/2, misjudging 0", split(us, "no", ua, "yes") == (F(1, 2), F(0), F(1, 2)))

# A genuine offer: his act adds value to one option and she takes it.
us = {"a": F(1, 2), "b": F(2, 5)}; ua = {"a": F(1, 2), "b": F(9, 10)}
loss, dM, I = split(us, "a", ua, "b")
check("genuine offer: her loss is negative and neither positive part is charged", loss == F(-2, 5) and max(dM, 0) == 0 and max(I, 0) == 0)

# Both at once: he imposes a cost on refusing AND deceives her into something worse than complying.
us = {"refuse": F(1), "comply": F(3, 5), "worse": F(1, 5)}; ua = {"refuse": F(1, 10), "comply": F(3, 5), "worse": F(1, 5)}
check("mixed: loss 4/5 = misjudging 2/5 + imposed 2/5", split(us, "refuse", ua, "worse") == (F(4, 5), F(2, 5), F(2, 5)))

# The alternative split (misjudging measured at baseline worths) gives a different attribution in the mixed case:
alt_M = max(us.values()) - us["worse"]           # 4/5: counts the whole loss as misjudging
check("measuring misjudging at baseline worths would call the whole mixed loss misjudging (4/5)", alt_M == F(4, 5))

# He already had her misjudging under the baseline and makes the world worse without changing her choice.
us = {"x": F(1), "y": F(1, 2)}; ua = {"x": F(1, 2), "y": F(1, 2)}
check("baseline misjudging 1/2; he lowers the better option; loss 0, misjudging falls 1/2, imposed cost 1/2 (charged)",
      split(us, "y", ua, "y") == (F(0), F(-1, 2), F(1, 2)))
print("ALL OK" if ok else "SOME FAILED")
