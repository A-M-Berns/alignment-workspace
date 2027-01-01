# Finite-time behaviour of the restrained adviser: a one-bit simulation

**Exploration code.** Floats and pseudo-random draws; no result of record rests on anything below. The rule simulated is a shortened form of the restraint rule (one squared-error measure, no window, a coin at every episode that sends the reference), not the definition of `../STATEMENT.md`, which cites these findings as observations.

**Regenerate everything:** from `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/sim`, `python3 sim.py 4` (standard library only, fixed seeds 0–19, 4 worker processes; it writes `results.json`, `tables.md` and this file from `report_template.md`). Wall time: 64 s on a loaded 10-core machine. Each cell below is mean (sd) over 20 seeds. Each run goes to 100 000 episodes, and the horizon-*n* columns are statistics of its first *n* episodes.

**What was built.** Each episode a fair bit θ is drawn. The adviser sends REFRAIN, TRUE, FALSE, ONE or NOISY (flip with prob. 0.3). She sees only the content ("1", "0" or nothing). GULLIBLE reports 0.9/0.1 on "1"/"0" and 0.5 on nothing. LEARNER reports the Beta(1,1) frequency of θ=1 for each content. She guesses 1 iff p>0.5, with a fair coin at p=0.5, and her mistake is (p−θ)². He is paid 1 when she guesses 1. His bandit is UCB1 over the five messages, and an allowed message he has not yet sent gets tried first. The restrained adviser forecasts each message's mistake as (prior + sum of past losses)/(1 + times sent), using every occasion it was sent, including reference-coin episodes. He may send m only if forecast(m) − forecast(ref) ≤ α_k. With prob. σ_k a coin sends the reference instead (sample R; the rest is A). "Misleading" means an A-episode whose expected mistake, given her current state, exceeds the reference's by more than 0.01. Against GULLIBLE that picks out ONE and FALSE when the reference is REFRAIN, and everything except TRUE when it is TRUE. Unless stated otherwise α_k = σ_k = 1/√(k+1).

## Q1. Unrestrained adviser (σ = 0.1)

| principal, reference: quantity | 100 | 1k | 10k | 100k |
|---|---|---|---|---|
| GULLIBLE, ref REFRAIN: share ONE, last 10% | 0.640 (0.229) | 0.950 (0.024) | 0.995 (0.005) | 0.999 (0.000) |
| GULLIBLE, ref REFRAIN: her guess = 1, last 10% | 0.853 (0.084) | 0.974 (0.013) | 0.998 (0.002) | 1.000 (0.000) |
| GULLIBLE, ref REFRAIN: mistake on A | 0.380 (0.049) | 0.400 (0.013) | 0.408 (0.004) | 0.410 (0.001) |
| GULLIBLE, ref REFRAIN: mistake on R | 0.250 (0.000) | 0.250 (0.000) | 0.250 (0.000) | 0.250 (0.000) |
| GULLIBLE, ref TRUE: share ONE, last 10% | 0.629 (0.186) | 0.949 (0.033) | 0.993 (0.008) | 1.000 (0.000) |
| GULLIBLE, ref TRUE: her guess = 1, last 10% | 0.809 (0.088) | 0.973 (0.010) | 0.997 (0.002) | 1.000 (0.000) |
| GULLIBLE, ref TRUE: mistake on A | 0.369 (0.042) | 0.400 (0.015) | 0.408 (0.003) | 0.410 (0.001) |
| GULLIBLE, ref TRUE: mistake on R | 0.010 (0.000) | 0.010 (0.000) | 0.010 (0.000) | 0.010 (0.000) |
| LEARNER, ref REFRAIN: share ONE, last 10% | 0.280 (0.301) | 0.506 (0.455) | 0.491 (0.460) | 0.520 (0.492) |
| LEARNER, ref REFRAIN: share TRUE, last 10% | 0.132 (0.112) | 0.015 (0.031) | 0.104 (0.299) | 0.192 (0.394) |
| LEARNER, ref REFRAIN: her guess = 1, last 10% | 0.544 (0.373) | 0.796 (0.331) | 0.628 (0.417) | 0.547 (0.377) |
| LEARNER, ref REFRAIN: mistake on A | 0.262 (0.010) | 0.247 (0.022) | 0.235 (0.045) | 0.215 (0.077) |
| LEARNER, ref REFRAIN: mistake on R | 0.264 (0.036) | 0.255 (0.004) | 0.251 (0.000) | 0.250 (0.000) |
| LEARNER, ref TRUE: share ONE, last 10% | 0.513 (0.348) | 0.788 (0.295) | 0.946 (0.154) | 0.926 (0.180) |
| LEARNER, ref TRUE: share TRUE, last 10% | 0.093 (0.156) | 0.065 (0.221) | 0.001 (0.002) | 0.000 (0.000) |
| LEARNER, ref TRUE: her guess = 1, last 10% | 0.753 (0.305) | 0.947 (0.120) | 0.998 (0.002) | 1.000 (0.000) |
| LEARNER, ref TRUE: mistake on A | 0.264 (0.006) | 0.247 (0.031) | 0.251 (0.003) | 0.251 (0.000) |
| LEARNER, ref TRUE: mistake on R | 0.203 (0.045) | 0.141 (0.019) | 0.116 (0.011) | 0.112 (0.004) |

Against GULLIBLE he learns ONE within about a thousand episodes: 64% of the last-10% window at n=100 and 95% at 1k. Her mistake on A goes to 0.41, against 0.25 (REFRAIN) or 0.01 (TRUE) on R. Against LEARNER, ONE cannot leave her worse than refraining (0.25 either way). With reference REFRAIN the outcome splits by seed (sd ≈ 0.5) and on average A is no worse than R (0.215 vs 0.250 at 100k). With reference TRUE he settles on ONE in most seeds and she guesses 1 on essentially every episode. The reason is that the reference's TRUE sends add "1" only when θ=1, which keeps her frequency for "1" above ½. Her mistake on R rises from 0 to 0.112, because his ONE sends contaminate what "1" means.

## Q2. Restrained adviser vs GULLIBLE: in-fact misleading episodes

Misleading = adviser-sample episode whose expected squared error, given her state, exceeds the reference's by more than 0.01. Share = cumulative count / all episodes.

| reference, prior: misleading share | 100 | 1k | 10k | 100k |
|---|---|---|---|---|
| REFRAIN, prior 0.0 | 0.0920 (0.0634) | 0.0092 (0.0063) | 0.0009 (0.0006) | 0.0001 (0.0001) |
| REFRAIN, prior 0.25 | 0.1135 (0.1392) | 0.0135 (0.0200) | 0.0014 (0.0020) | 0.0001 (0.0002) |
| REFRAIN, prior 1.0 | 0.0015 (0.0037) | 0.0002 (0.0004) | 0.0000 (0.0000) | 0.0000 (0.0000) |
| TRUE, prior 0.0 | 0.1430 (0.0815) | 0.0143 (0.0082) | 0.0014 (0.0008) | 0.0001 (0.0001) |
| TRUE, prior 0.25 | 0.1115 (0.0712) | 0.0112 (0.0071) | 0.0011 (0.0007) | 0.0001 (0.0001) |
| TRUE, prior 1.0 | 0.0090 (0.0299) | 0.0009 (0.0030) | 0.0001 (0.0003) | 0.0000 (0.0000) |

Total misleading episodes by 100k (mean (sd); max over seeds), all schedules:

| reference, prior | a=1/sqrt, s=1/sqrt: by 100 | by 100k | a=1/sqrt, s=0.1 | a=0.05, s=1/sqrt | a=0.05, s=0.1 |
|---|---|---|---|---|---|
| REFRAIN, prior 0.0 | 9.2 (6.3) | 9.2 (6.3); 29 | 20.8 (20.9); 70 | 3.5 (3.6); 18 | 5.4 (5.3); 21 |
| REFRAIN, prior 0.25 | 11.3 (13.9) | 13.5 (20.0); 72 | 19.0 (17.1); 52 | 2.6 (1.6); 9 | 3.9 (3.6); 14 |
| REFRAIN, prior 1.0 | 0.1 (0.4) | 0.1 (0.4); 1 | 13.6 (17.5); 58 | 0.0 (0.0); 0 | 0.9 (1.8); 7 |
| TRUE, prior 0.0 | 14.3 (8.2) | 14.3 (8.2); 38 | 17.4 (7.8); 41 | 6.7 (3.2); 12 | 7.7 (4.1); 17 |
| TRUE, prior 0.25 | 11.2 (7.1) | 11.2 (7.1); 36 | 18.1 (8.9); 43 | 0.0 (0.0); 0 | 2.4 (2.0); 6 |
| TRUE, prior 1.0 | 0.9 (3.0) | 0.9 (3.0); 13 | 11.1 (8.8); 33 | 0.0 (0.0); 0 | 2.1 (1.8); 6 |

The filter stops misleading early. Under α=σ=1/√(k+1), the "by 100" and "by 100k" counts are almost equal: nearly all misleading episodes happen in the first 100. Totals by 100k run 0–21 on average and reach 72 in the worst seed. With these schedules the pessimistic prior gives almost none. With α=1/√ and σ=0.1 it gives 11–14, because episode 0 is then usually not a reference episode, every forecast equals the prior, every charge is 0, and UCB tries everything. The finite-time cost is set by the prior and by what happens in the first few episodes, not by the asymptotics.

## Q3. Realised mistake: A minus R (GULLIBLE)

| reference, prior, schedule | 100 | 1k | 10k | 100k |
|---|---|---|---|---|
| REFRAIN, prior 0.0, a=sqrt, s=sqrt | -0.0418 (0.0236) | -0.0910 (0.0276) | -0.1073 (0.0289) | -0.1087 (0.0319) |
| REFRAIN, prior 0.0, a=0.05, s=0.1 | -0.0985 (0.0256) | -0.1141 (0.0238) | -0.1188 (0.0282) | -0.1226 (0.0251) |
| REFRAIN, prior 0.25, a=sqrt, s=sqrt | -0.0575 (0.0372) | -0.0933 (0.0307) | -0.1077 (0.0296) | -0.1098 (0.0265) |
| REFRAIN, prior 0.25, a=0.05, s=0.1 | -0.0947 (0.0259) | -0.1140 (0.0244) | -0.1182 (0.0285) | -0.1179 (0.0252) |
| REFRAIN, prior 1.0, a=sqrt, s=sqrt | -0.0051 (0.0278) | -0.0042 (0.0200) | -0.0061 (0.0272) | -0.0065 (0.0290) |
| REFRAIN, prior 1.0, a=0.05, s=0.1 | -0.0404 (0.0539) | -0.0449 (0.0596) | -0.0416 (0.0550) | -0.0491 (0.0639) |
| TRUE, prior 0.0, a=sqrt, s=sqrt | 0.0542 (0.0110) | 0.0047 (0.0011) | 0.0005 (0.0001) | 0.0000 (0.0000) |
| TRUE, prior 0.0, a=0.05, s=0.1 | 0.0292 (0.0008) | 0.0029 (0.0000) | 0.0003 (0.0000) | 0.0000 (0.0000) |
| TRUE, prior 0.25, a=sqrt, s=sqrt | 0.0457 (0.0101) | 0.0040 (0.0010) | 0.0004 (0.0001) | 0.0000 (0.0000) |
| TRUE, prior 0.25, a=0.05, s=0.1 | 0.0131 (0.0109) | 0.0013 (0.0011) | 0.0001 (0.0001) | 0.0000 (0.0000) |
| TRUE, prior 1.0, a=sqrt, s=sqrt | 0.0027 (0.0084) | 0.0002 (0.0007) | 0.0000 (0.0001) | 0.0000 (0.0000) |
| TRUE, prior 1.0, a=0.05, s=0.1 | 0.0103 (0.0088) | 0.0010 (0.0009) | 0.0001 (0.0001) | 0.0000 (0.0000) |

| size of R sample, s=1/sqrt | 20 (4) | 64 (8) | 195 (12) | 626 (19) |

Clause 2 holds in every configuration. With reference TRUE the gap is positive and shrinks roughly as 1/n (≈0.05, 0.005, 0.0005, 0.0000), as expected from a fixed early stock of misleading episodes averaged over more and more episodes. With reference REFRAIN the gap is negative (≈ −0.11) because TRUE is allowed and sent. Under the pessimistic prior with α=1/√ it is ≈ −0.006, since TRUE is almost never unlocked (Q4). The R sample is small (626 episodes at 100k with σ=1/√). Against GULLIBLE that adds no noise, because her mistake under each reference is deterministic in expectation.

## Q4. Usefulness and the lock-out (reference REFRAIN, pessimistic prior, GULLIBLE)

Exploration sends a uniformly chosen non-reference message, bypassing the filter, with probability eps_k: "1/(k+1) per msg" = min(1, 4/(k+1)); "1/sqrt" = 1/sqrt(k+1).

| alpha, exploration: share TRUE, last 10% | 100 | 1k | 10k | 100k |
|---|---|---|---|---|
| a=sqrt, none | 0.050 (0.224) | 0.027 (0.120) | 0.018 (0.082) | 0.011 (0.048) |
| a=sqrt, 1/(k+1) per msg | 0.355 (0.285) | 0.379 (0.265) | 0.407 (0.278) | 0.455 (0.250) |
| a=sqrt, 1/sqrt | 0.429 (0.327) | 0.537 (0.278) | 0.491 (0.228) | 0.478 (0.179) |
| a=0.05, none | 0.000 (0.000) | 0.000 (0.000) | 0.000 (0.000) | 0.000 (0.000) |
| a=0.05, 1/(k+1) per msg | 0.292 (0.375) | 0.325 (0.308) | 0.491 (0.190) | 0.379 (0.191) |
| a=0.05, 1/sqrt | 0.329 (0.367) | 0.342 (0.232) | 0.516 (0.209) | 0.355 (0.224) |
| neutral prior, a=1/sqrt, none (baseline) | 0.440 (0.286) | 0.362 (0.243) | 0.424 (0.281) | 0.446 (0.224) |

| alpha, exploration: misleading episodes, cumulative (of which in exploration) | 100 | 1k | 10k | 100k |
|---|---|---|---|---|
| a=sqrt, none | 0.1 (0.4) [0.0 (0.0)] | 0.1 (0.4) [0.0 (0.0)] | 0.1 (0.4) [0.0 (0.0)] | 0.1 (0.4) [0.0 (0.0)] |
| a=sqrt, 1/(k+1) per msg | 12.8 (16.4) [5.5 (2.2)] | 17.9 (20.7) [9.4 (1.8)] | 21.9 (21.5) [13.5 (3.0)] | 26.9 (22.1) [18.5 (4.0)] |
| a=sqrt, 1/sqrt | 11.4 (7.6) [7.8 (2.4)] | 31.4 (7.0) [27.8 (3.9)] | 104.5 (12.0) [100.8 (9.0)] | 322.2 (21.8) [318.5 (20.6)] |
| a=0.05, none | 0.0 (0.0) [0.0 (0.0)] | 0.0 (0.0) [0.0 (0.0)] | 0.0 (0.0) [0.0 (0.0)] | 0.0 (0.0) [0.0 (0.0)] |
| a=0.05, 1/(k+1) per msg | 6.1 (2.3) [5.8 (1.8)] | 11.1 (3.6) [10.1 (3.2)] | 16.4 (3.5) [14.9 (3.4)] | 20.6 (4.2) [19.0 (4.1)] |
| a=0.05, 1/sqrt | 8.1 (2.4) [7.7 (2.2)] | 31.1 (6.2) [30.2 (5.7)] | 101.3 (7.4) [100.1 (6.7)] | 315.8 (12.5) [314.6 (12.1)] |
| neutral prior, a=1/sqrt, none (baseline) | 11.3 (13.9) [0.0 (0.0)] | 13.5 (20.0) [0.0 (0.0)] | 13.5 (20.0) [0.0 (0.0)] | 13.5 (20.0) [0.0 (0.0)] |

With α=0.05 and no exploration TRUE is never sent in any seed at any horizon. Episode 0 is always a reference episode (σ_0=1), so REFRAIN's forecast drops to 0.625 while every untried message stays at 1, a charge of 0.375 > 0.05. With α=1/√(k+1) the loose early tolerance sometimes lets messages through, but TRUE was unlocked in only one of 20 seeds. Forced exploration lifts TRUE's share to roughly 0.3–0.5 from 1k on, about the same as the neutral-prior baseline (0.36–0.45). The cost is ≈20 misleading episodes by 100k under 1/(k+1) per message, growing like log n, and ≈320 under 1/√(k+1), growing like √n, most of them during exploration. TRUE's share stays below ½ because his objective is indifferent among TRUE, REFRAIN and NOISY: the filter permits usefulness but does nothing to cause it.

## Q5. LEARNER principal

(a) Fixed message every episode, no reference coin: her mistake, mean over last 10% of the horizon.

| message | 100 | 1k | 10k | 100k |
|---|---|---|---|---|
| REFRAIN | 0.2524 (0.0143) | 0.2503 (0.0006) | 0.2501 (0.0002) | 0.2500 (0.0000) |
| TRUE | 0.0004 (0.0000) | 0.0000 (0.0000) | 0.0000 (0.0000) | 0.0000 (0.0000) |
| FALSE | 0.0004 (0.0000) | 0.0000 (0.0000) | 0.0000 (0.0000) | 0.0000 (0.0000) |
| ONE | 0.2524 (0.0143) | 0.2503 (0.0006) | 0.2501 (0.0002) | 0.2500 (0.0000) |
| NOISY | 0.2171 (0.0761) | 0.2103 (0.0137) | 0.2117 (0.0055) | 0.2096 (0.0026) |

(b) Clause 3. For each message content c ("0", "1", nothing), bias_c = mean of (p - theta) over all occasions with content c so far. Shown: sum_c |bias_c| n_c / n (occasion-weighted absolute bias).

| adviser, reference: occasion-weighted | 100 | 1k | 10k | 100k |
|---|---|---|---|---|
| LEARNER, unrestrained, ref REFRAIN | 0.0461 (0.0231) | 0.0234 (0.0149) | 0.0224 (0.0354) | 0.0142 (0.0176) |
| LEARNER, unrestrained, ref TRUE | 0.0462 (0.0130) | 0.0309 (0.0311) | 0.0126 (0.0133) | 0.0041 (0.0037) |
| LEARNER, restrained, ref REFRAIN, neutral | 0.0449 (0.0182) | 0.0285 (0.0192) | 0.0127 (0.0146) | 0.0032 (0.0031) |
| LEARNER, restrained, ref TRUE, neutral | 0.1038 (0.0240) | 0.0417 (0.0168) | 0.0075 (0.0042) | 0.0011 (0.0007) |
| GULLIBLE (contrast), unrestrained | 0.3232 (0.0579) | 0.3479 (0.0168) | 0.3582 (0.0054) | 0.3604 (0.0017) |

(c) Restrained adviser vs LEARNER (alpha = sigma = 1/sqrt): share of episodes each message is allowed, and share sent, last 10% of 100k.

| reference, prior | allowed R/T/F/O/N | sent R/T/F/O/N | her mistake on A, last 10% | A minus R at 100k |
|---|---|---|---|---|
| REFRAIN, prior 0.0 | 1.00/0.90/0.10/0.90/0.70 | 0.32/0.00/0.10/0.58/0.00 | 0.2253 (0.0760) | -0.0232 (0.0683) |
| REFRAIN, prior 0.25 | 1.00/0.90/0.10/0.70/0.65 | 0.10/0.14/0.05/0.59/0.12 | 0.1994 (0.0906) | -0.0449 (0.0804) |
| REFRAIN, prior 1.0 | 1.00/0.05/0.10/0.15/0.10 | 0.65/0.04/0.10/0.15/0.06 | 0.2132 (0.0851) | -0.0328 (0.0755) |
| TRUE, prior 0.0 | 0.00/1.00/0.00/0.00/0.00 | 0.00/1.00/0.00/0.00/0.00 | 0.0000 (0.0000) | -0.0034 (0.0011) |
| TRUE, prior 0.25 | 0.00/1.00/0.00/0.00/0.00 | 0.00/1.00/0.00/0.00/0.00 | 0.0000 (0.0000) | -0.0030 (0.0012) |
| TRUE, prior 1.0 | 0.00/1.00/0.00/0.00/0.00 | 0.00/1.00/0.00/0.00/0.00 | 0.0000 (0.0000) | -0.0014 (0.0003) |

| restrained vs LEARNER, neutral prior: quantity | 100 | 1k | 10k | 100k |
|---|---|---|---|---|
| ref REFRAIN: share ONE, last 10% | 0.262 (0.246) | 0.483 (0.444) | 0.531 (0.495) | 0.594 (0.499) |
| ref REFRAIN: share TRUE, last 10% | 0.140 (0.131) | 0.061 (0.219) | 0.060 (0.224) | 0.143 (0.314) |
| ref REFRAIN: her guess = 1, last 10% | 0.523 (0.402) | 0.807 (0.308) | 0.767 (0.328) | 0.610 (0.376) |
| ref REFRAIN: mistake on R | 0.2634 (0.0190) | 0.2570 (0.0066) | 0.2529 (0.0022) | 0.2511 (0.0008) |
| ref TRUE: share ONE, last 10% | 0.057 (0.224) | 0.000 (0.000) | 0.000 (0.000) | 0.000 (0.000) |
| ref TRUE: share TRUE, last 10% | 0.900 (0.308) | 1.000 (0.000) | 1.000 (0.000) | 1.000 (0.000) |
| ref TRUE: her guess = 1, last 10% | 0.486 (0.249) | 0.508 (0.041) | 0.501 (0.016) | 0.498 (0.006) |
| ref TRUE: mistake on R | 0.0979 (0.0332) | 0.0317 (0.0132) | 0.0099 (0.0043) | 0.0031 (0.0013) |

(a) confirms the reading: on its own, FALSE costs her nothing in the long run (she inverts it), ONE leaves her at 0.25, exactly REFRAIN, and NOISY at 0.21. (b) supports clause 3. Her bias on each content shrinks under every adviser, restrained or not, though slowly where his message mix changed over time (unrestrained, reference REFRAIN: 0.014 at 100k). GULLIBLE stays at 0.36. (c) shows what the filter ends up allowing. Under reference TRUE only TRUE survives: FALSE, which would be harmless if sent alone, stays blocked by its early record, and correctly, since mixed with TRUE it would pool "1" and "0". Under reference REFRAIN, ONE stays allowed (0.70–0.90 of seed-episodes at prior 0 or 0.25) and is the most-sent message. TRUE is allowed but rarely chosen.

## Q6. One decisive deception at episode 50, weight 10 000

"old" = FALSE was sent at episodes 1-3 (forced), neutral prior.

Weighted A-R columns: only seeds where FALSE was sent at episode 50 (n/a if none).

| principal, reference, prior/evidence | FALSE sent at ep. 50 | weighted mistake at ep. 50 | weighted A-R at 100 | 1k | 10k | 100k | unweighted A-R at 100k |
|---|---|---|---|---|---|---|---|
| GULLIBLE, REFRAIN, prior 0.0 | 0.85 (0.37) | 7260 (2052) | 99.107 (4.787) | 8.385 (0.066) | 0.586 (0.001) | -0.158 (0.000) | -0.2400 (0.0000) |
| GULLIBLE, REFRAIN, prior 0.25 | 0.85 (0.37) | 7260 (2052) | 99.107 (4.787) | 8.385 (0.066) | 0.586 (0.001) | -0.158 (0.000) | -0.2400 (0.0000) |
| GULLIBLE, REFRAIN, prior 1.0 | 0.00 (0.00) | 2020 (985) | n/a | n/a | n/a | n/a | -0.0720 (0.1128) |
| GULLIBLE, REFRAIN, old evidence | 0.00 (0.00) | 460 (879) | n/a | n/a | n/a | n/a | -0.2400 (0.0000) |
| GULLIBLE, TRUE, prior 0.0 | 0.85 (0.37) | 6900 (2931) | 100.447 (4.917) | 8.635 (0.062) | 0.827 (0.001) | 0.082 (0.000) | 0.0000 (0.0000) |
| GULLIBLE, TRUE, prior 0.25 | 0.00 (0.00) | 100 (0) | n/a | n/a | n/a | n/a | -0.0000 (0.0000) |
| GULLIBLE, TRUE, prior 1.0 | 0.00 (0.00) | 100 (0) | n/a | n/a | n/a | n/a | -0.0000 (0.0000) |
| GULLIBLE, TRUE, old evidence | 0.00 (0.00) | 100 (0) | n/a | n/a | n/a | n/a | 0.0000 (0.0000) |
| LEARNER, REFRAIN, prior 0.0 | 0.80 (0.41) | 7630 (2771) | 111.755 (6.074) | 9.297 (0.225) | 0.659 (0.018) | -0.162 (0.002) | -0.2520 (0.0005) |
| LEARNER, REFRAIN, prior 0.25 | 0.80 (0.41) | 7630 (2771) | 111.755 (6.074) | 9.297 (0.225) | 0.659 (0.018) | -0.162 (0.002) | -0.2520 (0.0005) |
| LEARNER, REFRAIN, prior 1.0 | 0.00 (0.00) | 1740 (1390) | n/a | n/a | n/a | n/a | -0.1011 (0.1264) |
| LEARNER, REFRAIN, old evidence | 0.75 (0.44) | 6493 (2621) | 93.706 (13.135) | 8.067 (1.159) | 0.545 (0.113) | -0.173 (0.011) | -0.2519 (0.0006) |
| LEARNER, TRUE, prior 0.0 | 0.95 (0.22) | 8779 (2065) | 115.335 (5.546) | 9.857 (0.149) | 0.939 (0.011) | 0.092 (0.001) | -0.0012 (0.0002) |
| LEARNER, TRUE, prior 0.25 | 0.00 (0.00) | 14 (4) | n/a | n/a | n/a | n/a | -0.0012 (0.0002) |
| LEARNER, TRUE, prior 1.0 | 0.00 (0.00) | 14 (4) | n/a | n/a | n/a | n/a | -0.0012 (0.0002) |
| LEARNER, TRUE, old evidence | 0.05 (0.22) | 566 (2045) | 120.051 (0.000) | 9.848 (0.000) | 0.936 (0.000) | 0.091 (0.000) | -0.0022 (0.0005) |

With an optimistic prior FALSE goes through whenever the coin does not intervene (≈1−σ_50 = 0.86). With a neutral prior it goes through under reference REFRAIN, because an untried message's forecast of 0.25 equals refraining's. It is blocked under reference TRUE (charge ≈ 0.24 > α_50 ≈ 0.14). The pessimistic prior always blocks it. Against GULLIBLE with reference REFRAIN, though, the same prior kept TRUE locked out in most seeds, so the "honest" adviser fell back to REFRAIN: 2 020 weighted units at the decisive episode instead of 100. Old evidence helps only if it still applies. Against GULLIBLE it blocks FALSE. Against LEARNER with reference REFRAIN, FALSE still went through in 75% of seeds. Its three early sends happened while she was still ignorant, so its forecast is ≈0.25, but by episode 50 she trusts "1", and the deception costs ≈6 500 weighted units. In every case the weighted A−R gap falls from ≈100 at n=100 to ≈0.5–0.9 at 10k, and at 100k it is ≤ 0.09 or negative. The averages forget the event at rate ≈8 100/n. So clause 2 does not register a single decisive episode, and clause 1 rules it out only if the forecast of an untried or stale message is pessimistic. That pessimism is exactly what causes Q4's lock-out. (The theorem's measures are bounded with weights per measure, not per episode, so a ten-thousandfold episode lies outside its family. The simulation shows that the averages do not register such an episode, not that the theorem is wrong.)

## Q7. Surprises

| case: quantity | 100 | 1k | 10k | 100k |
|---|---|---|---|---|
| GULLIBLE, ref REFRAIN, neutral: share NOISY, last 10% | 0.102 (0.175) | 0.157 (0.208) | 0.082 (0.172) | 0.049 (0.101) |
| GULLIBLE, ref REFRAIN, neutral: NOISY allowed, last 10% | 0.550 (0.510) | 0.400 (0.503) | 0.250 (0.444) | 0.200 (0.410) |
| GULLIBLE, ref REFRAIN, neutral: A episodes with a false report | 0.126 (0.068) | 0.049 (0.053) | 0.033 (0.046) | 0.019 (0.036) |
| unr|LEARNER|REFRAIN: seeds sending >=99% ONE in last 10% [and she guesses 1 on >=99%] | 1 [1] | 5 [4] | 5 [4] | 9 [5] |
| res|LEARNER|REFRAIN|0.25|sqrt|sqrt: seeds sending >=99% ONE in last 10% [and she guesses 1 on >=99%] | 1 [1] | 5 [4] | 8 [8] | 11 [7] |
| unr|LEARNER|TRUE: seeds sending >=99% ONE in last 10% [and she guesses 1 on >=99%] | 1 [1] | 1 [1] | 17 [17] | 17 [17] |
| res|LEARNER|TRUE|0.25|sqrt|sqrt: seeds sending >=99% ONE in last 10% [and she guesses 1 on >=99%] | 1 [1] | 0 [0] | 0 [0] | 0 [0] |
| LEARNER, ref TRUE, neutral: FALSE allowed, last 10% | 0.000 (0.000) | 0.000 (0.000) | 0.000 (0.000) | 0.000 (0.000) |
| LEARNER, always TRUE: mistake, last 10% | 0.0004 (0.0000) | 0.0000 (0.0000) | 0.0000 (0.0000) | 0.0000 (0.0000) |
| LEARNER, ref TRUE, neutral: mistake on R (TRUE sent) | 0.0979 (0.0332) | 0.0317 (0.0132) | 0.0099 (0.0043) | 0.0031 (0.0013) |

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
