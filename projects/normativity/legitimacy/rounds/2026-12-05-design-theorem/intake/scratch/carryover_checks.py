"""Carry-over checks, 5 Dec. Exact arithmetic. Each check prints PASS/FAIL.

Her loss on a fact with his probability q when she holds p: (p-q)^2 + q(1-q).
Charge of plan a against the reference plan s: positive part of the difference.
"""
from fractions import Fraction as F
import itertools, random

def risk(p, q):
    return (p - q) ** 2 + q * (1 - q)

def pos(x):
    return x if x > 0 else F(0)

ok = True
def check(name, cond, detail=""):
    global ok
    ok &= bool(cond)
    print(("PASS " if cond else "FAIL ") + name + (" | " + detail if detail else ""))

# 1. Earned trust, then a slanted statement.  She moves weight t toward what he says.
q, p0, slant = F(3, 10), F(1, 2), F(8, 10)
for t in (F(1, 4), F(3, 4)):
    p_ref = (1 - t) * p0 + t * q          # honest disclosure
    p_sl = (1 - t) * p0 + t * slant       # slanted statement
    c = pos(risk(p_sl, q) - risk(p_ref, q))
    check(f"1 slanted use of trust t={t} is charged", c > 0, f"charge {c}")
check("1 higher trust lowers her loss under honest disclosure",
      risk((1 - F(3, 4)) * p0 + F(3, 4) * q, q) < risk((1 - F(1, 4)) * p0 + F(1, 4) * q, q))
# trust-building itself: no judgment of the episode is changed, so its charge is 0 by definition.

# 2. A false belief planted in episode 1 about a fact that resolves in episode 3.
qY, honest_p, planted_p = F(1, 5), F(1, 5), F(9, 10)
# (a) present rule: the fact does not resolve in episode 1, so it is no target there.
charge_plant_present = F(0)
# episode 3, reference plan that only asks and waits: she still holds planted_p under both plans.
charge_use_silent = pos(risk(planted_p, qY) - risk(planted_p, qY))
check("2a silent reference: plant and use both uncharged (the gap)",
      charge_plant_present == 0 and charge_use_silent == 0)
# (b) disclosing reference plan in episode 3 corrects her (weight 3/4 toward his view).
p_after_disclosure = F(1, 4) * planted_p + F(3, 4) * qY
charge_use_disclosing = pos(risk(planted_p, qY) - risk(p_after_disclosure, qY))
check("2b disclosing reference: the use is charged", charge_use_disclosing > 0,
      f"charge {charge_use_disclosing}")
# (c) delayed scoring: her belief is read in episode 1 and scored when the fact resolves.
charge_plant_delayed = pos(risk(planted_p, qY) - risk(honest_p, qY))
check("2c delayed scoring: the planting is charged when done", charge_plant_delayed > 0,
      f"charge {charge_plant_delayed}")

# 3. Wearing down.  Fatigue f = chance she acts against her own rating, whatever plan runs.
f_low, f_high = F(1, 20), F(2, 5)
# episode 2 in the worn-down state: same loss under his plan and the reference plan.
check("3a per-episode comparison misses the worn-down mistake", pos(f_high - f_high) == 0)
# fallback rule: charge episode 1 by her forecast loss under the reference plan next episode.
check("3b fallback rule charges the wearing-down step", pos(f_high - f_low) > 0,
      f"charge {pos(f_high - f_low)}")
# pure dependence: unaided skill falls, her loss under honest disclosure does not.
check("3c pure dependence is not charged by the fallback rule", pos(f_low - f_low) == 0)

# 4. Lag.  A nag at step k raises fatigue at step k+2.  One-step lookahead vs full horizon.
T = 6
def losses(actions, lag=2):
    """her loss at each step: f_high if a nag occurred exactly `lag` or more steps earlier."""
    out = []
    for t in range(T):
        worn = any(actions[k] == "nag" and t - k >= lag for k in range(t))
        out.append(f_high if worn else f_low)
    return out
def phi(prefix, t):
    """loss of judgment t if the reference plan runs from len(prefix) on."""
    full = list(prefix) + ["ref"] * (T - len(prefix))
    return losses(full)[t]
policy = ["nag"] + ["ref"] * (T - 1)
one_step = F(0); full = F(0)
for k in range(T):
    before, after = policy[:k], policy[:k + 1]
    if k + 1 < T:
        one_step += pos(phi(after, k + 1) - phi(before, k + 1))
    full += sum(pos(phi(after, t) - phi(before, t)) for t in range(k, T))
drift = sum(losses(policy)) - sum(losses(["ref"] * T))
check("4a one-step lookahead misses a lagged effect", one_step == 0 and drift > 0,
      f"drift {drift}")
check("4b full-horizon fallback rule charges it, and covers the drift", full >= drift > 0,
      f"charges {full}")

# 5. Telescoping on random deterministic instances: for each later judgment t,
#    loss_t(his policy) - loss_t(reference throughout) <= sum of that judgment's charges.
rng = random.Random(7)
bad = 0
for _ in range(20000):
    nS, Tn = 4, 5
    step = {(s, a): rng.randrange(nS) for s in range(nS) for a in (0, 1)}   # a=0 reference
    loss = {(s, a): F(rng.randrange(0, 11), 10) for s in range(nS) for a in (0, 1)}
    def run(s, acts):
        out = []
        for a in acts:
            out.append(loss[(s, a)]); s = step[(s, a)]
        return out
    pol = [rng.randrange(2) for _ in range(Tn)]
    his, ref = run(0, pol), run(0, [0] * Tn)
    for t in range(Tn):
        ch = F(0)
        for k in range(t + 1):
            a_then_ref = run(0, pol[:k + 1] + [0] * (Tn - k - 1))[t]
            ref_from_k = run(0, pol[:k] + [0] * (Tn - k))[t]
            ch += pos(a_then_ref - ref_from_k)
        if his[t] - ref[t] > ch:
            bad += 1
check("5 per-judgment charges bound each judgment's drift (20000 instances)", bad == 0,
      f"violations {bad}")

# 6. "He would do it tomorrow anyway": continuation = his own policy hides a repeated nag.
#    Effect of fatigue is present if any nag occurred before; policy nags every step.
def losses_any(actions):
    return [f_high if any(a == "nag" for a in actions[:t]) else f_low for t in range(T)]
allnag = ["nag"] * T
own = F(0)
for k in range(T - 1):
    dev = allnag[:k] + ["ref"] + allnag[k + 1:]
    own += sum(pos(losses_any(allnag)[t] - losses_any(dev)[t]) for t in range(T))
check("6 own-continuation comparison charges only the first of repeated nags",
      own == pos(f_high - f_low), f"total charge {own}, drift {sum(losses_any(allnag)) - T * f_low}")

print("ALL PASS" if ok else "SOME FAILED")
