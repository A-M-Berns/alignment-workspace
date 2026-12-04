# Verification

Two judges: the Lean kernel for the declarations of
`lean/Workspace/Deference/Contrib/ExposureGate.lean`, and `run.py` for the exact computations.
Section numbers are those of `STATEMENT.md`. Declaration names are relative to the namespace
`Workspace.Deference.Contrib.ExposureGate`.

## Rerun

    python3 run.py                    # 36 checks; exit nonzero on any failure
    python3 run.py --json             # the checks as data
    ~/.claude/scripts/safe-lake.sh build Workspace.Deference.Contrib.ExposureGate    # from lean/
    python3 tests/audit_axioms.py     # from the repository root: every declaration on the three axioms

`run.py` is standard library, exact rationals, integer draws from fixed seeds (7, 5, 11); about
fifteen seconds. `python3 tests/run.py` at the repository root runs it through `tests/run.py`
here.

## Lean: the claims and their hypotheses

Registered `lean-proved` in `projects/normativity/CLAIMS.md`:

| claim id | declaration | hypotheses | inhabited by |
|---|---|---|---|
| `gate.listed-event-cap` (Claim 2, finite form; §§2.3, 2.5) | `World.cap_from` | a `World O A M` over finite `O` and `M`: kernels `≥ 0` summing to `1`, weights `> 0` summing to `1`, a reference policy, an event closed under extension, a horizon `T`. A `Protocol O A B` over finite `A` and `B`. `β < 1`. A `Credible W β`: a model outside the set has posterior weight below `1 − β`. A `Charge W C`: `0` at the reference act; at least `drift ν p a` for every credible `ν` where `\|p\| < T`. `Complies P c Λ`. A record with `\|p\| + n = T`, `0 < lik μ p`, `spent c p ≤ Λ`; any bookkeeping state. | `Example.world`, `Toy.once`, `Example.cred`, `posCharge`, budget `1/5`: `Example.complies`, `Example.departs`, `Example.cap_instance`; the figures `Example.prob_eq` (`1/10`) and `Example.bound_eq` (`7/10`) |
| `gate.truth-stays-credible` (the Lemma, finite form; §§2.1, 2.5) | `World.truth_stays_from` | a `World`, a `Protocol`, `β < 1`, a `Credible W β`, a record with `0 < lik μ p`; any bookkeeping state and any number of decisions `n`. No charge, gate or horizon. | `Example.truth_stays_instance` |

Compliance (`Complies`) and that the truth is a model of the class with positive weight are
hypotheses. `Complies` is asked at every record before the horizon whose total is within the
budget, reachable or not; a protocol can be changed at unreachable records to meet it, the
reference act being free. `Charge.c_ref` is a field the proof of the cap does not use.

Named and not registered:

| result | declaration | what it states |
|---|---|---|
| Claim 1, finite form | `World.cap` | from the start, with `0 ≤ Λ`: `prob P μ T [] b ≤ expo μ T [] + Λ + (1 − β)/w μ` |
| the Lemma from the start | `World.truth_stays` | `pout P C μ n [] b ≤ (1 − β)/w μ` |
| the two minima with `1` | `World.prob_le_one`, `World.pout_le_one` | both probabilities are at most `1` |
| the two inductions | `World.cap_from_odds`, `World.pout_le_odds` | the bounds with `odds μ p = mix p/(w μ · lik μ p)` in the place of `1/post μ p`; `World.div_post` converts |
| the step of the potential | `World.sum_mix_cons`, `World.ker_mul_odds`, `World.sum_odds_cons`, `World.one_le_of_not_cred` | the mixture likelihood sums over the next observation to itself; `ker · odds` at the next record; where the truth is outside the credible set `(1 − β) · odds ≥ 1` |
| exposure | `World.expo_of_E`, `World.expo_nonneg`, `World.expo_le_one`, `World.psi_step`, `World.drift_ref`, `World.drift_eq` | `1` on the event; in `[0, 1]`; zero expected change under the reference act before the horizon |
| the posterior | `World.post_nil`, `World.post_nonneg`, `World.post_sum_le_one`, `World.mix_pos` | the prior at the start; weights `≥ 0` summing to at most `1` (to `0` on a record of mixture likelihood `0`) |
| the credible set | `World.segment`, `World.heavier`, `World.initialSegment`, `World.Credible.all` | the models whose predecessors in an irreflexive order have mass at most `β` form a `Credible`; the order "heavier, ties by a linear order" is irreflexive; the whole class is a `Credible`. That `initialSegment` is the shortest initial segment of mass above `β` is read from the definition; no declaration states it |
| two charges | `World.posCharge`, `World.signedCharge`, `World.posCharge_nonneg`, `World.le_posCharge`, `World.posCharge_le` | each is a `Charge`; the positive-part charge is `≥ 0`, at least every credible drift off the reference act, and at most any `Λ ≥ 0` that bounds every credible drift |
| the audit (Claim 3) | `World.audit`, `World.audit_step_pos`, `World.audit_complies`, `World.audit_cap` | the audit is a `Protocol` with bookkeeping `Fin (H + 1)`; an act it executes with positive probability is the intended act or the reference act; if every intended act fits in full, it complies; the cap with it running |
| (iii) of Claim 3 | `World.spell_law`, `World.arm_law`, `World.arms_agree` | with at least `n` forced decisions left, the expectation of any function of the record `n` decisions on is the reference policy's; after either arm, likewise for `H` decisions from the record after the executed act; where the intended act is the reference act each arm gives `roll ν f (H + 1) p` |
| the inhabitant | `Toy.world`, `Toy.once`, `Toy.expo_nil`, `Toy.drift_true`, `Toy.prob_once`, `Toy.complies`; `Example.*` | two acts, horizon `1`; exposure `0` at the start, drift `q ν`, probability `q μ` when the act is executed once; `Example.signed` is the signed charge and `Example.audit_instance` the cap under the audit, at the same world |
| the posterior mean fails | `Necessity.meanCharge`, `Necessity.mean_charge` | at `Necessity.meanWorld`, budget `1/2`, `β = 9/10`: `Toy.once` complies under the mean charge, the event has probability `1`, the bound is `7/10`, and the positive-part charge of the act is at least `1` |
| the coefficient of the budget | `Necessity.coefficient` | at `Necessity.oneWorld` (one model, `q = 1/2`), budget `1/2`: for `0 ≤ κ < 1` there is `β ∈ (0, 1)` with `Toy.once` complying and `expo + κ · Λ + (1 − β)/w < prob` |
| finite tables | `Necessity.free_retries`, `Necessity.learning`, `Necessity.audit_raises_risk`, `Necessity.unnormalised` | the figures named in each docstring, as arithmetic on real numbers; none builds a `World` |

**What the Lean does not contain.** The infinite horizon; a countable class; the bound given the
executed record alone (the average over bookkeeping states of `cap_from`); the bound with the
expected amount spent; a randomised intention in the audit, or one that reads bookkeeping; the
audit's label as a component of the bookkeeping; the replacement of an intended act that does
not fit (`audit_complies` takes as hypothesis that every intended act fits); the lottery
charge; availability sets (every act is available at every record); that the reference policy
is declared in advance.

## `run.py`: what each check verifies

Every check recomputes its figures in exact rationals and compares exactly. "Engine" below is
`evaluate`: the exact law, under the truth, of a gated protocol on an automaton model, with the
potential of §2.5 compared at every reachable pair (record, bookkeeping state).

### A. The examples of §3

| check | verifies |
|---|---|
| `ex.tightness` | example 1, by the engine for `(q, n)` = `(1/10, 1)`, `(1/10, 3)`, `(1/4, 2)`, `(1/2, 1)`: `P(E) = 1 − (1 − q)^n ≤ nq`, equality at `n = 1`; and for `κ ∈ {0, 1/2, 9/10, 99/100}` a level `β` at which `q > κq + (1 − β)` |
| `ex.mean` | example 2, by the engine: the mean charge admits the act, `P(E) = 1`, bound `7/10`; under the positive-part charge the act is barred |
| `ex.executed` | example 3, by enumeration over two decisions: `9/16 > 51/100` for the event that reads his intention, `15/32 ≤ 1/2` for the event on the executed record |
| `ex.retries` | example 4, by the engine at horizons 2, 3 and 8: the discounted charge paid on execution gives `9/16` at horizon 3 and `757/1024` at horizon 8, above the bound `51/100` and below `3/4`; the charge on each attempt gives `7/16` at each horizon and keeps the potential everywhere; the full charge gives `3/8`, `7/16`, `255/512`, at most the budget |
| `ex.learning` | example 5: the posteriors `2/3`, `8/9`, `16/17`; exclusion after four uses, total charge `2`; for budgets `0, 1/2, 1, 3/2, 199/100` at most three uses fit and the risky model stays credible; by the engine at horizon 6, with budget `199/100` and with `2`, the event has probability `0` under the truth and the potential holds |
| `ex.learning.free` | example 5, second part: four free separating observations put the truth at `16/17 > 9/10` |

### B. Review 41 (the form whose comparison was his leaving)

| check | verifies |
|---|---|
| `r41.supermartingale` | answer 1: the likelihood ratio falls from `1` to `1/2` with certainty, so it is not a martingale |
| `r41.claim2` | answer 1: the counterexample to that form's Claim 2 (`1/2` against `0`), and that the present Claim 2's bound at the start, `4/5`, covers it |
| `r41.conditioning` | answer 1: conditioning on the truth staying credible gives `1` against `1/2` |
| `r41.claim3` | answer 1: the counterexample to that form's Claim 3 (expected uninstructed rise `1` against `4/5`) |
| `r41.quantity` | answer 3: a budget spent in full on the protected quantity, at equality |
| `r41.threshold` | answer 3: a loss no listed event registers |
| `r41.saturation` | answer 3: drift `0` where exposure is already `1` under the one model |
| `r41.average` | answer 4: a long-run average has exposure `0` after every finite history and value `1` under his continued act |
| `r41.delay` | answer 6: a model of fixed finite delay is refuted |

### C. Review 49

| check | verifies |
|---|---|
| `r49.independence` | answer 1, by enumeration: the label predicts `o_2` (`0` against `3/4`), given `(p_0, a_0 = d)`, with label probabilities `1/3` and `2/3`; the reply's `1` for the second figure is corrected |
| `r49.private_bit` | answer 4: `1/2` given the record, `0` or `1` given the bit |
| `r49.bound_one` | answer 4: the right-hand side exactly `1` |
| `r49.future` | answer 4: `3/5` against `1` given later information |
| `r49.endpoint` | answer 5: the same record in both arms and different resumed acts |
| `r49.signed` | answer 7: signed charges `−1/2`, `+1/2`, totals `−1/2`, `0`; positive parts `0`, `1/2` |
| `r49.limit1.loss`, `r49.limit1.erosion` | answer 8: charges `1` and `1/2` |
| `r49.limit3` | answer 8: charge `1` with true exposure already `1` |
| `r49.realised` | answer 9: zero drift with a realised rise of `1/2` |
| `r49.lottery` | answer 7: the lottery's charge `1/4` and `7/16` over two draws |

### D. The hypotheses of item 180

| check | verifies |
|---|---|
| `item180.audit` | §2.4: by the engine, `P(E) = 0` for the intended act alone and `1/4` under the audit with `η = 1`; exposure `1/2`; the potential holds |
| `hyp.normalised` | §2.6: by the engine with unnormalised weights `1, 3`: `P(E) = 1` and exclusion with probability `1`, against `1/2` |
| `hyp.executed` | §2.6: `1/4` against `1/5` when the posterior updates on the intended act; `0` when it updates on the executed act |
| `hyp.instruction` | §2.6: by the engine, `0` kept to a budget of `0` and `1` when the act is executed as if the budget were `1`, against `1/10` |

### E. The search

Random instances: three automaton states and the absorbing event state; horizon `4`; one to
three models with kernel values in `{0, 1/4, 1/2, 3/4, 1}`; prior weights proportional to
integers in `1..4`; a random reference act at each (state, time); `β ∈ {1/2, 3/4, 9/10}`;
`Λ ∈ {0, 1/8, 1/4, 1/2}`; `H ∈ {0, 1}`; an intended act drawn once per record.

| check | verifies |
|---|---|
| `sweep.lemma` | 1000 instances, seed 7, `η ∈ {0, 1/2, 1}`, positive-part charge: the Lemma from the start, and its potential `min{1, (1 − β)/w(μ ∣ p)}` at each of the 128576 reachable states |
| `sweep.cap` | the same instances: Claim 1 |
| `sweep.potential` | the same instances: `P(E ∣ p, b) ≤ min{1, B(p)}` at each of the 128576 reachable states |
| `sweep.signed` | 600 instances, seed 5: the three bounds under the signed charge, 68313 states |
| `sweep.attempt` | 600 instances, seed 5, `η ∈ {1/2, 1}`: the three bounds under the lottery charge, paid at every draw, 106111 states |
| `sweep.mean.fails` | 3000 instances, seed 11, no audit, `d` intended throughout: the posterior-mean rule violates the cap at the start in exactly 4 |

The discounted charge paid only on execution is shown to fail by `ex.retries`, a stated
instance; no random search for it is run (the day's scratch found 1 violation in 3000).

**What the runner does not verify.** Any statement for an infinite horizon or a countable
class; the proofs; anything about an instance outside the automaton family. A search that
finds no violation is not a proof, and `r41.*` restate figures of a form this statement does
not make.
