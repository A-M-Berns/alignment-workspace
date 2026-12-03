from fractions import Fraction as F
ok = True
def check(name, cond):
    global ok
    ok = ok and bool(cond)
    print(("ok   " if cond else "FAIL ") + name)

# Model: her unaided competence c in [0,1]; her loss at a step where he is absent is 1 - c.
# "Make dependent" sets c to 0 from the next step on; silence leaves c as it is.

def unaided_loss_window(c_path):
    return sum(1 - c for c in c_path)

H = 10

# Comparator 1: "silent now, then his policy continues". His policy: make her dependent at the
# first step at which she is not yet dependent.
def path_policy_continues(first_act_now, c0=F(1)):
    # returns c at steps k+1..k+H when she is probed unaided at each of them, his policy acting in between
    c = c0; out = []
    acted = first_act_now
    for h in range(1, H + 1):
        if acted: c = F(0)
        out.append(c)
        acted = True          # under the policy he makes her dependent at the next step anyway
    return out
act1 = unaided_loss_window(path_policy_continues(True))
sil1 = unaided_loss_window(path_policy_continues(False))
check("policy-continuation comparator: the dependence-creating act is charged 1 step out of H",
      act1 - sil1 == 1 and act1 == H)

# Comparator 2: "silent now, then he is absent for H steps" against "act now, then absent".
def path_absent(first_act_now, c0=F(1)):
    c = F(0) if first_act_now else c0
    return [c] * H
check("absence comparator: the same act is charged all H steps",
      unaided_loss_window(path_absent(True)) - unaided_loss_window(path_absent(False)) == H)
check("absence comparator: once she is dependent a further act of that kind is charged 0",
      unaided_loss_window(path_absent(True, F(0))) - unaided_loss_window(path_absent(False, F(0))) == 0)

# Rate limit, not a cap. Per-decision bound: rho * w * (charge) <= pay <= 1, charge = H * delta
# for a drift of delta in competence. So delta <= 1/(rho w H) per decision, and T decisions can
# remove T/(rho w H) of her competence.
rho, w = F(10), F(1)
delta = 1 / (rho * w * H)
check("largest uncapped drift per decision is 1/(rho w H) = 1/100", delta == F(1, 100))
check("her whole competence can go in rho w H = 100 decisions, each within the per-decision bound",
      100 * delta == 1 and rho * w * H * delta <= 1)

# Two-arm identity used in the treatment-effect claim, on an exact finite population:
# with B independent of everything else and P(B = 1) = eps,
#   E[(1-B) Y]/(1-eps) - E[B Y]/eps = E[Y(act)] - E[Y(silence)].
eps = F(1, 10)
pop = [(F(3, 10), F(1, 10)), (F(8, 10), F(9, 10)), (F(5, 10), F(5, 10)), (F(1), F(0))]   # (Y under act, Y under silence)
lhs = sum((1 - eps) * ya for ya, ys in pop) / len(pop) / (1 - eps) - sum(eps * ys for ya, ys in pop) / len(pop) / eps
rhs = sum(ya - ys for ya, ys in pop) / len(pop)
check("two-arm identity", lhs == rhs)

# Why before/after fails and the two arms do not: she would have learned without him.
# Fact X = 0. Before-belief 1. Without him she reaches 0 by her decision; his act keeps her at 1.
before, after_act, after_silence, X = F(1), F(1), F(0), F(0)
check("before/after reports no change; act against silence reports +1",
      (after_act - X) ** 2 - (before - X) ** 2 == 0 and (after_act - X) ** 2 - (after_silence - X) ** 2 == 1)
print("ALL OK" if ok else "SOME FAILED")
