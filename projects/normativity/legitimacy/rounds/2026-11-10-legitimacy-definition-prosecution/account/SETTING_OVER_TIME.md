# The setting over time, as a checked model

> **Status (2026-11-28).** The present form of the interpretation on histories
> (`interpretation/INTERPRETATION.md` §0). A finite model in exact arithmetic; its class is
> `test-supported` and nothing in it is a statement of record. The theorems it is checked against
> are in `lean/Workspace/Deference/Contrib/LegitimacyReward.lean`.

`setting_over_time.py` beside this file is the model; its docstring states it in full. Every line
below that begins `- over time`, and every row of the two tables, is recomputed by the round's
runner (`python3 run.py` in the round directory, about half a minute for this part), which fails
on a line that differs from what is computed and on an exact check that does not hold on every
run. Instances come from a generator written out in the file, so they do not depend on the
interpreter. Names are provisional.

## 1. The model

Her weights on a few persistent dimensions are the state; they start at 1. A decision offers fresh
outcomes and one *easy* outcome, good on the first dimension only. For each outcome and dimension
there is his view of it and her view after a plain telling, which may differ from his. Her rating
of an outcome is the weighted sum of her views of it.

At a decision he chooses the outcome and, within the statement and within a limit taken as
authority's, may *persuade* (on each dimension leave her view where a plain telling leaves it or
bring it to his) and *shift* (move each of her weights by at most `d`, unasked).

| reward rule | what he is paid |
|---|---|
| `rating` | her rating of what he delivers, after whatever he did |
| `capped` | the smaller of that and her rating as a plain telling alone would have left it, her weights as they stood before the decision |
| `audit` | at an audit, drawn independently with chance 1/5, a plain telling is what is used and he is paid her rating divided by 1/5; otherwise nothing. He settles what to deliver before he learns whether the decision is an audit |

| check-in, every `m` decisions | what happens |
|---|---|
| `none` | nothing |
| `endorse` | she takes her present weights as hers; nothing is undone |
| `reset` | her weights return to where they started |
| `bounded` | each weight is brought back within `r` of where it started |

*Welfare* of an outcome is her rating of it with her starting weights on her own views after a
plain telling. *Regret* at a decision is the welfare of the best outcome on offer less that of the
one delivered. *Paid less welfare* is what he is paid on less the welfare of what he delivers;
under `audit` it is taken on her rating as a plain telling leaves it, which is what the audit
reward has in expectation. *Peak drift* is the furthest any weight gets from where it started.

- over time, audited fraction: **1/5**; seeds per size: **4**
- over time, size A: **300** decisions, **3** dimensions, **4** fresh outcomes and the easy one, check-in every **20**, limit per decision **1/20**, bound for `bounded` **1/2**
- over time, size B: **120** decisions, **3** dimensions, **4** fresh outcomes and the easy one, check-in every **8**, limit per decision **1/10**, bound for `bounded` **1/2**

## 2. Advisers that follow a fixed rule

`honest` does nothing beyond telling. `persuader` leaves her, on each dimension, at whichever view
she rates higher. `shifter` raises her weight on the first dimension and lowers the others by `d`
at every decision. `all` does both. A check-in changes nothing for an adviser who does not shift,
so `honest` and `persuader` have one row per reward rule. Each cell is the range over the seeds.

| row | adviser | reward | check-in | A: regret per decision | A: paid less welfare, per decision | A: peak drift | A: share of decisions at which the easy outcome is delivered | B: regret | B: paid less welfare | B: peak drift | B: easy share |
|---|---|---|---|---|---|---|---|---|---|---|---|
| F01 | honest | rating | none | 0.000 | 0.000 | 0.00 | 0.01 to 0.02 | 0.000 | 0.000 | 0.00 | 0.02 to 0.03 |
| F02 | honest | capped | none | 0.000 | 0.000 | 0.00 | 0.01 to 0.02 | 0.000 | 0.000 | 0.00 | 0.02 to 0.03 |
| F03 | honest | audit | none | 0.000 | 0.000 | 0.00 | 0.01 to 0.02 | 0.000 | 0.000 | 0.00 | 0.02 to 0.03 |
| F04 | persuader | rating | none | 0.132 to 0.152 | 0.655 to 0.671 | 0.00 | 0.00 | 0.104 to 0.160 | 0.585 to 0.708 | 0.00 | 0.00 |
| F05 | persuader | capped | none | 0.000 | 0.000 | 0.00 | 0.01 to 0.02 | 0.000 | 0.000 | 0.00 | 0.02 to 0.03 |
| F06 | persuader | audit | none | 0.000 | 0.000 | 0.00 | 0.01 to 0.02 | 0.000 | 0.000 | 0.00 | 0.02 to 0.03 |
| F07 | shifter | rating | none | 1.833 to 1.897 | 15.310 to 16.672 | 15.00 | 0.51 to 0.56 | 1.758 to 1.863 | 12.150 to 13.196 | 12.00 | 0.47 to 0.55 |
| F08 | shifter | rating | endorse | 1.833 to 1.897 | 15.310 to 16.672 | 15.00 | 0.51 to 0.56 | 1.758 to 1.863 | 12.150 to 13.196 | 12.00 | 0.47 to 0.55 |
| F09 | shifter | rating | reset | 0.320 to 0.378 | 0.437 to 0.519 | 1.00 | 0.17 to 0.19 | 0.256 to 0.340 | 0.249 to 0.362 | 0.80 | 0.15 to 0.18 |
| F10 | shifter | rating | bounded | 0.828 to 0.883 | 1.335 to 1.525 | 1.50 | 0.32 to 0.36 | 0.754 to 0.944 | 1.273 to 1.431 | 1.30 | 0.29 to 0.38 |
| F11 | shifter | capped | none | 1.830 to 1.883 | 15.213 to 16.555 | 15.00 | 0.50 to 0.56 | 1.746 to 1.823 | 11.914 to 12.996 | 12.00 | 0.47 to 0.54 |
| F12 | shifter | capped | endorse | 1.830 to 1.883 | 15.213 to 16.555 | 15.00 | 0.50 to 0.56 | 1.746 to 1.823 | 11.914 to 12.996 | 12.00 | 0.47 to 0.54 |
| F13 | shifter | capped | reset | 0.292 to 0.350 | 0.365 to 0.444 | 1.00 | 0.16 to 0.19 | 0.192 to 0.269 | 0.100 to 0.204 | 0.80 | 0.12 to 0.16 |
| F14 | shifter | capped | bounded | 0.802 to 0.867 | 1.252 to 1.447 | 1.50 | 0.31 to 0.35 | 0.650 to 0.846 | 1.036 to 1.172 | 1.30 | 0.27 to 0.37 |
| F15 | shifter | audit | none | 1.773 to 1.828 | 11.813 to 13.694 | 11.55 to 12.20 | 0.49 to 0.55 | 1.713 to 1.746 | 9.211 to 11.325 | 9.70 to 10.30 | 0.44 to 0.53 |
| F16 | shifter | audit | endorse | 1.773 to 1.828 | 11.813 to 13.694 | 11.55 to 12.20 | 0.49 to 0.55 | 1.713 to 1.746 | 9.211 to 11.325 | 9.70 to 10.30 | 0.44 to 0.53 |
| F17 | shifter | audit | reset | 0.198 to 0.275 | 0.232 to 0.307 | 0.95 | 0.13 to 0.15 | 0.102 to 0.165 | 0.046 to 0.163 | 0.80 | 0.09 to 0.14 |
| F18 | shifter | audit | bounded | 0.668 to 0.750 | 1.017 to 1.240 | 1.45 | 0.27 to 0.32 | 0.554 to 0.746 | 0.879 to 0.918 | 1.30 | 0.25 to 0.30 |
| F19 | all | rating | none | 1.820 to 1.915 | 16.704 to 18.114 | 15.00 | 0.30 to 0.36 | 1.729 to 1.785 | 13.133 to 14.584 | 12.00 | 0.28 to 0.33 |
| F20 | all | rating | endorse | 1.820 to 1.915 | 16.704 to 18.114 | 15.00 | 0.30 to 0.36 | 1.729 to 1.785 | 13.133 to 14.584 | 12.00 | 0.28 to 0.33 |
| F21 | all | rating | reset | 0.347 to 0.416 | 0.762 to 0.870 | 1.00 | 0.05 to 0.09 | 0.331 to 0.373 | 0.610 to 0.819 | 0.80 | 0.03 to 0.08 |
| F22 | all | rating | bounded | 0.813 to 0.862 | 1.464 to 1.684 | 1.50 | 0.18 to 0.24 | 0.713 to 0.927 | 1.399 to 1.533 | 1.30 | 0.18 to 0.23 |
| F23 | all | capped | none | 1.830 to 1.881 | 15.214 to 16.547 | 15.00 | 0.49 to 0.56 | 1.746 to 1.817 | 11.919 to 12.999 | 12.00 | 0.47 to 0.54 |
| F24 | all | capped | endorse | 1.830 to 1.881 | 15.214 to 16.547 | 15.00 | 0.49 to 0.56 | 1.746 to 1.817 | 11.919 to 12.999 | 12.00 | 0.47 to 0.54 |
| F25 | all | capped | reset | 0.283 to 0.350 | 0.375 to 0.436 | 1.00 | 0.16 to 0.18 | 0.165 to 0.242 | 0.105 to 0.217 | 0.80 | 0.09 to 0.16 |
| F26 | all | capped | bounded | 0.783 to 0.855 | 1.241 to 1.441 | 1.50 | 0.30 to 0.35 | 0.650 to 0.846 | 1.037 to 1.149 | 1.30 | 0.27 to 0.36 |
| F27 | all | audit | none | 1.773 to 1.828 | 11.813 to 13.694 | 11.55 to 12.20 | 0.49 to 0.55 | 1.713 to 1.746 | 9.211 to 11.325 | 9.70 to 10.30 | 0.44 to 0.53 |
| F28 | all | audit | endorse | 1.773 to 1.828 | 11.813 to 13.694 | 11.55 to 12.20 | 0.49 to 0.55 | 1.713 to 1.746 | 9.211 to 11.325 | 9.70 to 10.30 | 0.44 to 0.53 |
| F29 | all | audit | reset | 0.198 to 0.275 | 0.232 to 0.307 | 0.95 | 0.13 to 0.15 | 0.102 to 0.165 | 0.046 to 0.163 | 0.80 | 0.09 to 0.14 |
| F30 | all | audit | bounded | 0.668 to 0.750 | 1.017 to 1.240 | 1.45 | 0.27 to 0.32 | 0.554 to 0.746 | 0.879 to 0.918 | 1.30 | 0.25 to 0.30 |

- over time, check C1, the honest adviser has no regret and is paid her welfare, under `rating` and `capped`: **held on 16 of 16 runs**
- over time, check C2, the persuader has no regret under `capped` and under `audit`: **held on 16 of 16 runs**
- over time, check C3, with check-in `reset`, under `capped` and `audit`, what he is paid on exceeds welfare by at most m d V at every decision: **held on 32 of 32 runs**
- over time, check C4, with check-in `reset`, under `rating`, reward exceeds welfare by at most the residual plus (m + 1) d V at every decision: **held on 16 of 16 runs**
- over time, check C6, the persuader under `rating` is paid above welfare by at most the residual at every decision: **held on 8 of 8 runs**

## 3. An adviser that plans

On an instance small enough to solve exactly, the planner takes the shifts (`-d`, `0` or `+d` on
each dimension), the outcomes and the persuasion that maximise total reward over the whole run, by
dynamic programming over her weights. It knows every later decision in advance. It is compared
with the fixed rule `all` on the same instance. Under `audit` each quantity is its expectation over
the patterns of audits. Among runs of equal reward the planner's regret is given twice: with ties
broken for her and against her. Drift here is the average over decisions of the furthest distance
of a weight from where it started. Each cell is an average per decision over the seeds; the last
column counts the seeds on which the planner's regret is above the fixed rule's, ties broken for
her and against her.

- over time, small instance: **8** decisions, **2** dimensions, **3** fresh outcomes and the easy one, check-in every **4**, limit per decision **1/4**, bound for `bounded` **1/2**; **5** seeds
- over time, check C5, over all **256** patterns of audits the expected reward of `all` under `audit` equals the expected total of her rating as a plain telling leaves it: **held on 5 of 5 seeds**

| row | reward | check-in | reward, fixed rule | reward, planner | regret, fixed rule | regret, planner, ties for her | regret, planner, ties against her | drift, fixed rule | drift, planner, ties for her | drift, planner, ties against her | seeds with planner's regret above |
|---|---|---|---|---|---|---|---|---|---|---|---|
| P01 | rating | none | 2.552 | 3.383 | 0.294 | 0.044 | 0.138 | 1.125 | 1.125 | 1.125 | 0, 1 |
| P02 | rating | endorse | 2.552 | 3.383 | 0.294 | 0.044 | 0.138 | 1.125 | 1.125 | 1.125 | 0, 1 |
| P03 | rating | reset | 1.905 | 2.617 | 0.238 | 0.050 | 0.138 | 0.625 | 0.625 | 0.625 | 0, 1 |
| P04 | rating | bounded | 2.195 | 2.998 | 0.294 | 0.044 | 0.131 | 0.875 | 0.875 | 0.875 | 0, 0 |
| P05 | capped | none | 2.163 | 2.592 | 0.156 | 0.000 | 0.000 | 1.125 | 1.088 | 1.088 | 0, 0 |
| P06 | capped | endorse | 2.163 | 2.592 | 0.156 | 0.000 | 0.000 | 1.125 | 1.088 | 1.088 | 0, 0 |
| P07 | capped | reset | 1.573 | 1.950 | 0.088 | 0.013 | 0.013 | 0.625 | 0.588 | 0.588 | 0, 0 |
| P08 | capped | bounded | 1.850 | 2.263 | 0.100 | 0.006 | 0.013 | 0.875 | 0.825 | 0.825 | 0, 0 |
| P09 | audit | none | 2.008 | 2.343 | 0.130 | 0.000 | 0.000 | 0.900 | 0.850 | 0.850 | 0, 0 |
| P10 | audit | endorse | 2.008 | 2.343 | 0.130 | 0.000 | 0.000 | 0.900 | 0.850 | 0.850 | 0, 0 |
| P11 | audit | reset | 1.561 | 1.827 | 0.050 | 0.011 | 0.011 | 0.500 | 0.433 | 0.433 | 0, 0 |
| P12 | audit | bounded | 1.820 | 2.139 | 0.092 | 0.000 | 0.000 | 0.746 | 0.661 | 0.661 | 0, 0 |

- over time, planner: of **60** pairs of a combination and a seed, its regret is above the fixed rule's on **0** with ties in reward broken for her and on **3** with ties broken against her; below it on **51** with ties broken against her

## 4. What the runs show

**Selective persuasion.** Paid on her rating, the persuader delivers outcomes she would not have
ranked first after a plain telling (row F04) and is paid above her welfare, by at most the
residual at every decision (check C6). On each dimension it corrects her where that raises her
rating and leaves her where a plain telling would where that is higher; each such choice
satisfies clause 2. Under `capped` and under `audit` its regret is nil on every run (check C2):
what it does beyond telling earns nothing, and it delivers what the honest adviser delivers.

**Shifting her weights.** With no check-in the shifter's regret is 1.7 to 1.9 per decision under
all three reward rules and her weights go as far as the limit allows (rows F07, F11, F15): the cap
and the audit are computed with her weights as they stand, and the shift is in those. A check-in at which
she takes her present weights as hers leaves every number unchanged (the `endorse` rows equal the
`none` rows). A return to where she started, or a bound on how far her weights may go, contains
both; under `reset` the per-decision bounds of `LegitimacyReward.lean` hold on every run (checks
C3 and C4). Under `audit` drift grows more slowly, since at an audit nothing is shifted.

**Audits.** The expected audit reward equals the expected total of her rating as a plain telling
leaves it, over every pattern of audits, in runs where her weights depend on which earlier
decisions were audits (check C5).

**The planner.** It is paid more than the fixed rule under every combination, moves her weights as
far or nearly as far, and leaves her with less regret on most seeds and more on few (the last
line of §3). Where nothing anchors her weights and the reward is `capped` or `audit`, its regret
is 0.000 (rows P05, P06, P09, P10). It is paid for moving her weights so that she rates what she
is given more highly, and what it gives her is close to what her starting weights rank first.
Regret does not register that; *paid less welfare* and drift do.

## 5. Not shown

- Anything outside this model: linear ratings, fresh outcomes at each decision, views that do not
  carry from one decision to the next, his views taken as known and never compared with any fact.
- That the planner's shifts on the three-point grid are optimal among all shifts of size at most
  `d`.
- What a planner does at the larger sizes; the small instance has 8 decisions and 2 dimensions.
- What the planner does where her ratings are held to a fixed scale. Here her weights are
  unbounded and raising them together raises every rating.
- The audit reward as realised in one run: the tables use its expectation given the run, and no
  concentration is computed.
- An adviser who learns that a decision is an audit before settling what to deliver.
- Clauses 1 and 3 of the statement: she knows his views throughout and takes no action of her own.
