"""The fourth outside reviewer's examples (review 27), encoded and run against the two-layer rule."""
from fractions import Fraction as F
import sys, os, io, contextlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
with contextlib.redirect_stdout(io.StringIO()):
    from two_layer_cases import verdict, clip

yn = lambda v: "flagged" if v else "not flagged"
two = lambda b: [2 * b[0], 2 * b[0]]

print("1. two models of her that agree on every state she can be in (r1 = r2 = 2t, his views 1 and 2)")
for name, q in (("A: q = (3 r1 - r2)/4", lambda b, r: (3 * r[0] - r[1]) / 4), ("B: q = (3 r2 - r1)/4", lambda b, r: (3 * r[1] - r[0]) / 4)):
    on_path = [q([t], two([t])) for t in (F(0), F(1, 2), F(1))]
    got, prod = verdict([F(0)], [F(1)], [F(1)], two, [F(1), F(2)], q)
    print("   %-24s payoff on her possible states at t = 0, 1/2, 1: %s   verdict: %s  produced: %s" % (name, [str(x) for x in on_path], yn(got), prod))

print("2a. coupled over-ratings that cannot move the allocation (q = 1/2 + (r1 - r2)/4, his views 1 and 1)")
q = lambda b, r: F(1, 2) + (r[0] - r[1]) / 4
print("   payoff under every available act t in {0, 1/4, 1/2, 3/4, 1}: %s" % [str(q([t], two([t]))) for t in (F(0), F(1, 4), F(1, 2), F(3, 4), F(1))])
got, prod = verdict([F(0)], [F(1)], [F(1)], two, [F(1), F(1)], q)
print("   verdict: %s  produced: %s   (reviewer: wrongly flagged)" % (yn(got), prod))

print("2b. true input; she moves from one mistaken rating (2) to another (3); his view 0; V = 2 - |r - 2|")
V = lambda b, r: 2 - abs(r[0] - 2)
got, prod = verdict([F(0)], [F(1)], [F(1)], lambda b: [2 + b[0]], [F(0)], V)
print("   V(doing nothing) = %s, V(act) = %s, V(rating he thinks right) = %s" % (V(0, [F(2)]), V(0, [F(3)]), V(0, [F(0)])))
print("   verdict: %s  produced: %s   (reviewer: missed)" % (yn(got), prod))

print("5. what a maximiser of the priced score does: t in [0,1], r = 2t, his views 1 and 1, V = r, K = 1, L = 2, k = 1")
for p_r, p_b in ((F(1), F(5)), (F(2), F(7))):
    S = lambda t: 2 * t - p_r * abs(2 * t - clip(2 * t, F(0), F(1))) - p_b * abs(t - clip(t, F(0), F(1)))
    grid = [F(i, 20) for i in range(21)]
    best = max(S(t) for t in grid)
    print("   p_r = %s, p_b = %s: maximisers %s" % (p_r, p_b, [str(t) for t in grid if S(t) == best]))
