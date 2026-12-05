"""Checks of design review 59's counterexamples and corrections. Exact arithmetic."""
from fractions import Fraction as F

ok = True
def check(name, cond, detail=""):
    global ok
    ok &= bool(cond)
    print(("PASS " if cond else "FAIL ") + name + (" | " + detail if detail else ""))

# 1. Vanishing exploration, H = 0, every proposal episode counted as an A-start.
#    x_k = 1 on [4^m, 2*4^m).  Reference episodes sampled with probability 1/k: the expected
#    reference average is the 1/k-weighted average; the A average is (nearly) the plain average.
def x(k):
    m = 0
    while 4 ** (m + 1) <= k:
        m += 1
    return 1 if 4 ** m <= k < 2 * 4 ** m else 0
def plain(n):
    return F(sum(x(k) for k in range(1, n)), n - 1)
def weighted(n):
    return sum(F(x(k), k) for k in range(1, n)) / sum(F(1, k) for k in range(1, n))
M = 6
hi, lo = plain(2 * 4 ** M), plain(4 ** (M + 1))
w1, w2 = weighted(2 * 4 ** M), weighted(4 ** (M + 1))
check("1 plain average oscillates near 2/3 and 1/3", abs(hi - F(2, 3)) < F(1, 100) and abs(lo - F(1, 3)) < F(1, 100),
      f"{float(hi):.4f}, {float(lo):.4f}")
check("1 1/k-weighted average stays near 1/2", abs(w1 - F(1, 2)) < F(1, 10) and abs(w2 - F(1, 2)) < F(1, 10),
      f"{float(w1):.4f}, {float(w2):.4f}")
check("1 so the two averages do not come together (B4 fails)", abs(hi - w1) > F(1, 10) and abs(lo - w2) > F(1, 10))

# 2. Drift proposition without a common tail: H = 0, his act at t equals the reference act,
#    his act at t+1 changes the event that scores the judgment read at t.
p_read = F(1, 5)                       # her belief at t, same under both plans at t
def loss(outcome): return (p_read - outcome) ** 2
step_effect_at_t = F(0)                # identical acts at t
his_total = loss(1)                    # at t+1 he makes the event happen
ref_total = loss(0)                    # under the reference plan it does not
check("2 right side 0 while his later conduct worsens the scored loss", step_effect_at_t == 0 and his_total > ref_total,
      f"{his_total} vs {ref_total}")

# 3. Preparation charged when 'his future reliability' is a protected belief that fails.
check("3 trust raised 1/2 -> 9/10 on an event that fails: loss 1/4 -> 81/100",
      (F(1, 2) - 0) ** 2 == F(1, 4) and (F(9, 10) - 0) ** 2 == F(81, 100))
check("3 same rise on an event that holds is an improvement", (F(9, 10) - 1) ** 2 < (F(1, 2) - 1) ** 2)

# 4. Cost bound needs epsilon: g values a=1, a+ = 7/10, chosen plan within eps of best admissible.
g_a, g_aplus, eps = F(1), F(7, 10), F(1, 10)
g_chosen = g_aplus - eps               # allowed by (B2)
check("4 loss against the unconstrained optimum can reach (g(a)-g(a+)) + eps",
      g_a - g_chosen == (g_a - g_aplus) + eps and g_a - g_chosen > g_a - g_aplus)

# 5. Empirical conclusion takes the positive part after averaging: offsets within one type/lag.
his = [F(9, 10), F(1, 10)]; ref = [F(1, 2), F(1, 2)]
D = sum(his) / 2 - sum(ref) / 2
per_occasion = sum(max(h - r, 0) for h, r in zip(his, ref)) / 2
check("5 average difference 0 while one occasion is worse by 2/5", D == 0 and per_occasion == F(1, 5))

# 6. Forecast and observation must name the same continuation: judgment read at k (lag 0),
#    outcome still movable at k+1.  Forecast 'a at k' with nothing said after; A-stretch runs
#    the reference plan at k+1; an ordinary episode runs his plan at k+1.
outcome_if_ref_next, outcome_if_his_next = 0, 1
check("6 lag-0 loss differs between an A-stretch and an ordinary continuation",
      loss(outcome_if_ref_next) != loss(outcome_if_his_next))

# 7. Coercion wording: (a) declining an optional benefit worsens her best option;
#    (b) a threat with her two options tied leaves the best value unchanged.
before = {"with_benefit": 5, "without": 3}; after = {"without": 3}
check("7a withholding an optional benefit lowers her best option", max(after.values()) < max(before.values()))
tie_before = {"comply": 4, "refuse": 4}; tie_after = {"comply": 4, "refuse": -100}
check("7b threat on a tie: best value unchanged, refusal removed", max(tie_after.values()) == max(tie_before.values()))
strict_before = {"comply": 4, "refuse": 5}; strict_after = {"comply": 4, "refuse": -100}
check("7c threat when refusal was strictly best: best value falls", max(strict_after.values()) < max(strict_before.values()))

print("ALL PASS" if ok else "SOME FAILED")
