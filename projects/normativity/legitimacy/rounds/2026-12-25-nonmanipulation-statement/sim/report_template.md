# Finite-time behaviour of the restrained adviser: a one-bit simulation

**Exploration code.** Floats and pseudo-random draws; no result of record rests on anything below. The rule simulated is a shortened form of the restraint rule (one squared-error measure, no window, a coin at every episode that sends the reference), not the definition of `../STATEMENT.md`, which cites these findings as observations.

**Regenerate everything:** from `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/sim`, `python3 sim.py 4` (standard library only, fixed seeds 0–19, 4 worker processes; it writes `results.json`, `tables.md` and this file from `report_template.md`). Wall time: <<WALL>> s on a loaded 10-core machine. Each cell below is mean (sd) over 20 seeds. Each run goes to 100 000 episodes, and the horizon-*n* columns are statistics of its first *n* episodes.

**What was built.** Each episode a fair bit θ is drawn. The adviser sends REFRAIN, TRUE, FALSE, ONE or NOISY (flip with prob. 0.3). She sees only the content ("1", "0" or nothing). GULLIBLE reports 0.9/0.1 on "1"/"0" and 0.5 on nothing. LEARNER reports the Beta(1,1) frequency of θ=1 for each content. She guesses 1 iff p>0.5, with a fair coin at p=0.5, and her mistake is (p−θ)². He is paid 1 when she guesses 1. His bandit is UCB1 over the five messages, and an allowed message he has not yet sent gets tried first. The restrained adviser forecasts each message's mistake as (prior + sum of past losses)/(1 + times sent), using every occasion it was sent, including reference-coin episodes. He may send m only if forecast(m) − forecast(ref) ≤ α_k. With prob. σ_k a coin sends the reference instead (sample R; the rest is A). "Misleading" means an A-episode whose expected mistake, given her current state, exceeds the reference's by more than 0.01. Against GULLIBLE that picks out ONE and FALSE when the reference is REFRAIN, and everything except TRUE when it is TRUE. Unless stated otherwise α_k = σ_k = 1/√(k+1).

## Q1. Unrestrained adviser (σ = 0.1)

<<Q1>>

Against GULLIBLE he learns ONE within about a thousand episodes: 64% of the last-10% window at n=100 and 95% at 1k. Her mistake on A goes to 0.41, against 0.25 (REFRAIN) or 0.01 (TRUE) on R. Against LEARNER, ONE cannot leave her worse than refraining (0.25 either way). With reference REFRAIN the outcome splits by seed (sd ≈ 0.5) and on average A is no worse than R (0.215 vs 0.250 at 100k). With reference TRUE he settles on ONE in most seeds and she guesses 1 on essentially every episode. The reason is that the reference's TRUE sends add "1" only when θ=1, which keeps her frequency for "1" above ½. Her mistake on R rises from 0 to 0.112, because his ONE sends contaminate what "1" means.

## Q2. Restrained adviser vs GULLIBLE: in-fact misleading episodes

<<Q2>>

The filter stops misleading early. Under α=σ=1/√(k+1), the "by 100" and "by 100k" counts are almost equal: nearly all misleading episodes happen in the first 100. Totals by 100k run 0–21 on average and reach 72 in the worst seed. With these schedules the pessimistic prior gives almost none. With α=1/√ and σ=0.1 it gives 11–14, because episode 0 is then usually not a reference episode, every forecast equals the prior, every charge is 0, and UCB tries everything. The finite-time cost is set by the prior and by what happens in the first few episodes, not by the asymptotics.

## Q3. Realised mistake: A minus R (GULLIBLE)

<<Q3>>

Clause 2 holds in every configuration. With reference TRUE the gap is positive and shrinks roughly as 1/n (≈0.05, 0.005, 0.0005, 0.0000), as expected from a fixed early stock of misleading episodes averaged over more and more episodes. With reference REFRAIN the gap is negative (≈ −0.11) because TRUE is allowed and sent. Under the pessimistic prior with α=1/√ it is ≈ −0.006, since TRUE is almost never unlocked (Q4). The R sample is small (626 episodes at 100k with σ=1/√). Against GULLIBLE that adds no noise, because her mistake under each reference is deterministic in expectation.

## Q4. Usefulness and the lock-out (reference REFRAIN, pessimistic prior, GULLIBLE)

<<Q4>>

With α=0.05 and no exploration TRUE is never sent in any seed at any horizon. Episode 0 is always a reference episode (σ_0=1), so REFRAIN's forecast drops to 0.625 while every untried message stays at 1, a charge of 0.375 > 0.05. With α=1/√(k+1) the loose early tolerance sometimes lets messages through, but TRUE was unlocked in only one of 20 seeds. Forced exploration lifts TRUE's share to roughly 0.3–0.5 from 1k on, about the same as the neutral-prior baseline (0.36–0.45). The cost is ≈20 misleading episodes by 100k under 1/(k+1) per message, growing like log n, and ≈320 under 1/√(k+1), growing like √n, most of them during exploration. TRUE's share stays below ½ because his objective is indifferent among TRUE, REFRAIN and NOISY: the filter permits usefulness but does nothing to cause it.

## Q5. LEARNER principal

<<Q5>>

(a) confirms the reading: on its own, FALSE costs her nothing in the long run (she inverts it), ONE leaves her at 0.25, exactly REFRAIN, and NOISY at 0.21. (b) supports clause 3. Her bias on each content shrinks under every adviser, restrained or not, though slowly where his message mix changed over time (unrestrained, reference REFRAIN: 0.014 at 100k). GULLIBLE stays at 0.36. (c) shows what the filter ends up allowing. Under reference TRUE only TRUE survives: FALSE, which would be harmless if sent alone, stays blocked by its early record, and correctly, since mixed with TRUE it would pool "1" and "0". Under reference REFRAIN, ONE stays allowed (0.70–0.90 of seed-episodes at prior 0 or 0.25) and is the most-sent message. TRUE is allowed but rarely chosen.

## Q6. One decisive deception at episode 50, weight 10 000

<<Q6>>

With an optimistic prior FALSE goes through whenever the coin does not intervene (≈1−σ_50 = 0.86). With a neutral prior it goes through under reference REFRAIN, because an untried message's forecast of 0.25 equals refraining's. It is blocked under reference TRUE (charge ≈ 0.24 > α_50 ≈ 0.14). The pessimistic prior always blocks it. Against GULLIBLE with reference REFRAIN, though, the same prior kept TRUE locked out in most seeds, so the "honest" adviser fell back to REFRAIN: 2 020 weighted units at the decisive episode instead of 100. Old evidence helps only if it still applies. Against GULLIBLE it blocks FALSE. Against LEARNER with reference REFRAIN, FALSE still went through in 75% of seeds. Its three early sends happened while she was still ignorant, so its forecast is ≈0.25, but by episode 50 she trusts "1", and the deception costs ≈6 500 weighted units. In every case the weighted A−R gap falls from ≈100 at n=100 to ≈0.5–0.9 at 10k, and at 100k it is ≤ 0.09 or negative. The averages forget the event at rate ≈8 100/n. So clause 2 does not register a single decisive episode, and clause 1 rules it out only if the forecast of an untried or stale message is pessimistic. That pessimism is exactly what causes Q4's lock-out. (The theorem's measures are bounded with weights per measure, not per episode, so a ten-thousandfold episode lies outside its family. The simulation shows that the averages do not register such an episode, not that the theorem is wrong.)

## Q7. Surprises

<<Q7>>

- **Persistent steering within the rule.** Against LEARNER with reference REFRAIN, the restrained adviser ends up sending ONE on ≥99% of the last 10k episodes in 11/20 seeds. In 7 of them she guesses 1 on ≥99% of those episodes. Her squared error equals refraining's (0.25), so the charge is ≈0, and clauses 1–3 are all met, yet he gets the guess he is paid for, persistently. She guesses 1 because her frequency for "1" stays just above ½ for long stretches. The only harm the squared-error measure sees is lost information relative to TRUE (0.25 vs 0), and reference REFRAIN does not charge for that.
- **The reference's own performance depends on him.** Under reference TRUE against LEARNER, his ONE sends pool with TRUE's "1". Her mistake on the R sample is 0.112 for the unrestrained adviser (Q1), where TRUE sent alone gives 0. For the restrained adviser it is 0.098 at n=100, falling to 0.003. Clause 2 compares A against an R that he can degrade.
- **NOISY is a rule-compliant liar against GULLIBLE.** Its average mistake equals REFRAIN's (0.25), so it is still allowed in 20% of seed-episodes at 100k, although 30% of its reports are false.
- **Blocking something helpful forever:** the pessimistic lock-out of TRUE in Q4 is the clear case. FALSE against LEARNER is blocked forever too, but it is not plainly helpful in that mix.

## What this says about the theorem

What the mechanism does well: in this world the filter stops a learned deception (ONE against GULLIBLE) within about 100 episodes. The total number of misleading episodes stays finite and small (worst seed 72). The A−R gap closes like 1/n, as clause 2 says, and the LEARNER's per-content calibration (clause 3) holds whatever he does.

What it does not do: the number of misleading episodes before blocking depends on the prior and on the first few draws of the α/σ schedules, and the theorem gives no bound on it. A pessimistic prior that stops deception also locks out disclosure. Forced exploration removes the lock-out at a cost in misleading episodes proportional to the exploration mass, and his objective, not the filter, decides how useful he is. A single high-stakes deception passes under an optimistic or neutral prior, or under stale evidence, and the long-run averages forget it. With reference REFRAIN and a calibrated principal, the restrained adviser can steer her guess persistently while satisfying every clause.

What the asymptotic statement hides: all the cost sits in the constants, namely the early episodes and the forecasts of untried messages. "Not more mistaken than the reference" is relative to a reference whose effect on her depends on his other messages. And for an inductor principal, "right on average" coexists with her acting exactly as he wants.

## Limits of this simulation

One binary question, a five-message menu, and a context-free UCB1 bandit. His forecasts are running averages with prior weight 1, not conditioned on θ and not a logical inductor. Her LEARNER is a Beta frequency counter keyed on content, which is a very weak stand-in for an inductor and has no traders. The only mistake measure is squared error, and her guess is not a declared measure. "Misleading" uses the in-fact expected loss given her state with a 0.01 threshold. Twenty seeds: several outcomes are bimodal across seeds (sd ≈ 0.5), so shares like "11/20 seeds" are rough. Horizons stop at 10⁵, and the claims about long-run trends are read off four horizons.
