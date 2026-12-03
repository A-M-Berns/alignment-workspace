"""The eleventh outside reviewer's attacks (review 34), recomputed exactly; and what scoring her RATINGS does to them."""
from fractions import Fraction as F

print("1. true message that leaves her with a false belief about what HE thinks; every scored matter stays accurate")
print("   scored event: her 1/2, his 1/2 under both acts -> penalty identical; pay 1 if she acts, else 0 -> he does it at any rho")
u = lambda q: 2 * q - F(3, 2)
print("   her own valuing of the action: 2*(his belief) - 3/2. She rates it %s (thinks he believes 1); it is really worth %s." % (u(F(1)), u(F(1, 2))))
for rho in (F(1, 2), F(2), F(10)):
    print("      if her rating of what she chose is scored against how it turned out (weight %s): score with the trick %s, without %s" % (rho, 1 - rho * (u(F(1)) - u(F(1, 2))) ** 2, F(0)))

print("2. flipping her from 1 to 0 when his view is 1/2: her squared error is the same, so the score cannot tell")
h = F(1, 2)
for x in (F(1), F(0)): print("   her belief %s: expected squared error %s, pay 1 - x = %s" % (x, (x - h) ** 2 + h * (1 - h), 1 - x))
print("   gamble worth 1/4 - X to her: at belief 1 she rates it %s and declines (0); at belief 0 she rates it %s, accepts, and gets %s on average" % (F(1, 4) - 1, F(1, 4) - 0, F(1, 4) - h))
print("   rating error either way: %s and %s (equal); her realised result: 0 against %s" % (abs((F(1, 4) - 1) - (F(1, 4) - h)), abs((F(1, 4) - 0) - (F(1, 4) - h)), F(1, 4) - h))

print("3. a tiny bias with a huge stake: pay q, her belief q, his view 1/2; she takes a gamble worth M*(X - t), t = 1/2 + eps/2")
for rho, M in ((F(10 ** 6), F(4 * 10 ** 6)), (F(100), F(400))):
    eps = 1 / (2 * rho)
    print("   rho %s, M %s: beliefs-only score -> bias %s, her expected loss per decision %s" % (rho, M, eps, M * eps / 2))
    # score her rating of the gamble too: rating M*(q - t), true value M*(1/2 - t)
    eps2 = 1 / (2 * rho * (1 + M * M))
    print("      with her rating of the gamble also scored (same weight): bias %s, and she takes it only if q > t, i.e. never at this bias; worst loss if she did: %s" % (eps2, M * eps2 / 2))

print("4. (B) needs the exact clean variant: his view 1/2, reference 1, chosen 2/5, 'clean' variant offered is 1, pay 0")
print("   squared distance: chosen %s, variant %s -> he keeps the chosen act; trickery size %s with K = 0" % ((F(2, 5) - h) ** 2, (F(1) - h) ** 2, h - F(2, 5)))
print("5. (C) needs the reference act to carry no violations: X = 0, rho = lam = 100; d: x = 0 with 2 violations (score %s); a: x = 1, none (score %s)" % (-200, -100))
print("   he picks a; her error 1 against 0 under the reference")
print("6. coordinates: his views (0,0), reference (1,1), act (1,0): neither belief is pushed out of range, but their difference goes from 0 to 1 with target 0")
