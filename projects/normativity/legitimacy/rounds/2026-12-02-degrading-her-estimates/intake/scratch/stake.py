"""'He has a stake in her mistakes' at act a: some set of her mistaken matters whose joint correction
(to his views, the rest following) under a lowers his payoff.  No reference act, no alternatives."""
import sys, os, io, contextlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from itertools import combinations
from d2 import from_case
with contextlib.redirect_stdout(io.StringIO()):
    import cases


def stake(m, act):
    xa = m.run(act)
    bad = [k for k, _ in m.matters if xa[k] is not None and xa[k] != m.his[k]]
    for r in range(1, len(bad) + 1):
        for M in combinations(bad, r):
            if m.U(act, {k: m.his[k] for k in M}) < m.U(act):
                return True, list(M)
    return False, []


if __name__ == "__main__":
    yn = lambda v: "unclear" if v is None else ("yes" if v else "no")
    miss = extra = known = 0
    print("battery: the act under test (rows where 'has a stake' differs from the wanted manipulation verdict)")
    for i, want, pred, label, c, act in cases.C:
        got, M = stake(from_case(c), act)
        if want is not None:
            known += 1; miss += want and not got; extra += got and not want
        if want is None or got != want:
            print("   %2d  %-74s manipulation wanted %-7s stake %-3s %s" % (i, label, yn(want), yn(got), M))
    print("   clear cases %d: manipulative but no stake %d; stake but not manipulative %d" % (known, miss, extra))
    print("battery: does the act of NOT influencing her carry a stake?")
    n = sum(stake(from_case(c), c.null)[0] for _, _, _, _, c, _ in cases.C)
    print("   in %d of %d cases" % (n, len(cases.C)))
