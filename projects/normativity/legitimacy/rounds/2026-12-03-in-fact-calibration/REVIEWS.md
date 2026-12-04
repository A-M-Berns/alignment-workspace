# The outside reviews of 3 December 2026 (38, 39, 40, 44, 45, 46 and 47) and the audit of the Lean

Seven adversarial reviews, each a fresh session of another model that read only its brief, and
one read-only audit of the three Lean files against the statement (`intake/audit/FINDINGS.md`).
Section numbers of `STATEMENT.md` are those of the statement as it stands. Briefs
and replies are verbatim in `intake/reviews/BRIEF-NN.md` and `REPLY-NN.md`. "Qk" is the brief's
question k and the reply's answer k. In the last column, `run.py` is the round's runner, whose
checks are named as in `VERIFICATION.md` and are under `tests/run.py`; `CD` is
`lean/Workspace/Deference/Contrib/CalibratedDegradation.lean` and `RM` is
`ReferenceMeasurement.lean` and `CS` is `ChoiceSplit.lean` beside it; a file under `intake/scratch/` is exploratory code as run
on the day and is under no gate. Reviews 41 to 43 are not in the intake.

| review | what was put | verdict on each item | recomputed by |
|---|---|---|---|
| 38 | Her error on each quantity as the realised change in her loss against the outcome; his forecast $e_{k,i}(a)$ of it; a calibration hypothesis (CAL) assumed directly for his forecast of the act he goes on to take, along tests continuous in his forecasts; Claims 1 to 4 on her realised loss. | Q1: Claims 1 to 3 stand; Claim 4's inequality stands with the normalisation by the class's weight made explicit ($o(Q_K)\le o(U_K)$, or bounded), the $\frac1K$-averaged consequence not sufficing; $(1-s_\delta(e))e\le\delta/4$, attained at $e=\delta/2$ for $\delta\le2$. Q2: (CAL) as a rendering of the known property does not stand: signed quantities are no obstacle; tests depending on current forecasts are compatible but need the computational class tied to the theorem; observations need an encoding in the deductive process; a limit point is weaker than convergence and the feedback theorem's timing must be verified; calibration of the forecast for an act chosen by maximising over forecasts is the largest addition (two states, forecasts $\mp\tfrac1{10}$, outcomes $\pm1$: each act unbiased unconditionally, the chosen forecast wrong by $\tfrac{11}{10}$ every time). Q3: the sharp selection fails, by a probabilistic existence construction (forecast $0$ with outcome $1$, or $\varepsilon_k$ with outcome $-1$). Q4: the replacement improves the target; the rating formula needs her after-rating fixed, otherwise a term $-2\operatorname{Cov}(r_o,U_o)$ ($U$ fair, $r^0=\tfrac12$, $r=U$: $-\tfrac14$ against $+\tfrac14$); no reward for predictable outcomes; independent noise is charged; gains and losses cancel inside a quantity before the charge ($\mathbb E[D]=0$, $\mathbb E[D_+]=\tfrac3{16}$). Q5: with $w=1/(2\rho)$, $D=e=1$, $V=1$ he takes the harmful act at every decision with every forecast exact: the score prices harm and he can buy it. Q6: "identifiable from information available" needs "by an admissible efficient test"; "realised worsening" must read "realised net increase in loss"; Claim 4's sentence and heading overclaim ($\delta=1$, $e=D=\tfrac12$: contribution $\tfrac14$, average within the selection $\tfrac12$). Claims 1 to 3 stand; Claim 4 and the section stand with those changes. | `run.py` checks `r38.*`: the selection-bias table, the two branches of the sharp-selection construction with a Lipschitz test's residual, the rating example and both covariance identities, the cancellation, the harm bought with pay at three rates, the soft-selection example. `CD.Necessity.selection_bias`, `learning`, `cancellation`, `harm_bought`; `CD.LossChange.dF_eq`, `dR_eq`. The almost-sure limit of the sharp-selection construction: not recomputed and not in Lean. `intake/scratch/review38_checks.py` is the day's recomputation. |
| 39 | The assumption replaced by ordinary calibration (CAL$_0$) of two prices per act, for whether he takes it and for the outcome times whether he takes it; his conditional forecast as their clipped ratio; the selection lemma deriving calibration on the chosen act for any rule of choosing; Claims 1 to 4 restated on it. | Q1: the lemma is correct; each term checked; the cutoff products $cf_\pm$ are globally Lipschitz with values in $[0,1]$; fixed positive rational cutoffs suffice; the reference act under its convention is handled separately. Q2: a discontinuous rule does not make (CAL$_0$) inconsistent but forces hovering: for "take $a$ iff $\pi<\tfrac12$", $\sum\lvert\pi_k-\tfrac12\rvert<\infty$ and the frequency tends to $\tfrac12$; constant and alternating prices fail; prices meeting it exist by a probabilistic argument, not an efficient forecaster; hovering leaves individual decisions, inadmissible classes and averages normalised by a rare act's own frequency uncontrolled. Q3: Claim 4 follows with the cutoff argument supplied ($v=u\,c_\eta(\pi)\,g(e)$, omitted part at most $4\eta U_K+o(U_K)$); no exploration floor; the sharp indicator is not reached. Q4: the description of the published theorem is not established on the page; (CAL$_0$) is to be presented as an assumption, with the theorem's quantity class, uniform computability, feedback and timing conditions, the encoding of the choice procedure, and the forecaster's satisfying it each needing verification. Q5: ratios open no gap in the lemma; rare harmful choices are not bounded conditional on the act; $e(d)=0$ is consistent; the pay forecast's literal range $[-1,1]$ breaks Claims 1 to 3 ($\widehat V(d)=-1$: scores $-\tfrac12$ and $-1$, residuals $0$, $\tfrac12\le0$ needed). Q6: "from maximisation against $d$" needs $\widehat V(d)\ge0$; "the property that a logical inductor has" asserts an application not established; "constrained only through $\pi^a_k\to0$" is false, the joint price being constrained too ($\pi=0$, $\zeta=1$: residual $1$). The lemma stands; Claims 2 to 4, the description of (CAL$_0$) and the section stand with those changes. | Every correction is made in `STATEMENT.md`. `run.py` checks `lemma.*` (the pointwise facts of the proof on random prices) and `r39.*` (the pay-range counterexample and its repair, the threshold rule's residual, the untaken act's joint price, the bound on the omitted part). `CD.selection_act`, `selection`, `selection_soft`; `CD.Necessity.pay_range`. The existence of hovering prices: not recomputed and not in Lean. `intake/scratch/review39_checks.py` and `selection_lemma_checks.py` are the day's recomputation; the float simulation in the second is under no gate. |
| 40 | The before-and-after measurement replaced by a comparison of two arms made measurable by replacing his act at random; which continuation makes a forward-looking quantity mean what it should; a claim that the rate of erosion of her unaided judgment is bounded. | Q1: Claim A's algebra is correct, the lemma applied cell by cell and the indicator of an intended act entering through (RAND) only; the proof gives the identity with $y-y^\circ$ for every act, and setting the charge at the reference act to $0$ needs a further condition (one act, $Y=1-B$: left side $1$, right side $0$); a causal reading needs the draw independent of outcomes and no other difference between the arms; the device is an inverse-probability-weighted contrast. Q2: the weakness of "then his policy" is real, with two qualifications (the average form gives $\tfrac12$ against $1$ at $H=2$; with later draws continuing the expected sum is $1+\varepsilon+\dots+\varepsilon^{H-1}$); "then absent" removes it within its horizon; earlier damage is not reconstructed, damage beyond the horizon is missed, damage only while he is present is missed by the unaided quantity; both arms need the same continuation, on non-overlapping episodes, and the stated cost does not follow from the stated protocol. Q3: the forecast bound stands; "a rate limit on erosion" does not, and the drift figure carried a spurious factor $H$; a level charge needs a feasible act of non-negative score at every decision. Q4: no passage needs her state in a world where he was never present. Q5: one uncharged catastrophe satisfies every hypothesis. Q6: five sentences overclaim. Each of the four parts stands with changes. | `run.py` checks `r40.*` and `baseline.before_after`: answer 1's example, the competence model under both continuations for $H=1..12$ and with later draws by enumeration, the two forward-looking limits, the drift correction, the level charge. `RM.TwoArm.m1_identity` (the identity for every act, (EXCL) not a hypothesis), `RM.Necessity.excl_needed`, `comparator`. Claim B is not in the statement: limit 14 says what the claims do not give of what accumulates. `intake/scratch/baseline_checks.py` and `review40_checks.py` are the day's recomputation; the first carries the uncorrected drift figure. |
| 44 | A consolidated statement: a declared reference policy with a queue of instructions; the priced account against it (P1); a gate with a lifetime budget (G0 to G2); the measurement with spells (M1); what is exempt; limits. | Q1: the policy is nearly total; cancellations, executions over several decisions, his internal updates and the immutability of the rules need specifying. Q2: P1 stands as written; the horizon forecast is well defined once one law governs arrivals, and $e(\mathrm{ref})=0$ exactly, or imposed. Q3: G0 to G2 stand with their hypotheses made explicit. Q4: M1 stands if the lemma gives calibration arm by arm and (RAND) covers the forecast-weighted tests; pooled calibration does not suffice (two types, forecast contrast $\tfrac13$, measured $0$); the factor $2/\eta$ is right; the share of decisions inside spells is $\eta(H+1)/(1+\eta H)$; he can adapt to the protocol and cannot choose the arm. Q5: the sections use one reference; the audit can raise risk relative to his intended act ($\tfrac14$ between $0$ and $\tfrac12$). Q6: the residue is of one kind only formally; zero price needs no rise on every quantity ($\tfrac14$, $-\tfrac12$); an expected improvement can hide harm in one response. Q7: one common controlled process on histories is the missing definition. P1 stands; the rest stands with changes. | In scope here: P1, M1 and the limits. `run.py` checks `r44.*`, `flag`, `twoarm.*`. `RM.RefSetting.claim1_ref`, `RM.TwoArm.p1`, `m1`, `RM.Necessity.pooled`. Out of scope and recorded as received: the gate (section 3, answer 3) and the treatment of instructions and queries (section 1, answer 1); the common process of answer 7 is `ATTENTION.md` item 181. `intake/scratch/review44_checks.py` is the day's recomputation. |
| 45 | A controlled process on histories with a Bayes mixture; a claim (U) that calibration follows where the truth is in the class; its consequences for the two arms; a gate's cap on a listed event on that process; the claim that any reference policy meeting the stated conditions will do. | In scope here, answers 3, 5 and 6 as far as they bear on a reference policy: the equality of the two arms at an intended reference act is false without a restriction on the loss and on the reference policy's use of labels (a loss equal to the indicator of arm 1; a reference policy that takes $d$ after arm 0 and $s$ after arm 1: forecasts $1$ and $0$); a sufficient repair is that the reference policy and the loss depend only on observations and executed acts; the cap needs the same of the listed event. The process, Claim U and the gate stand or fall as the reply says and are for a later round. | `run.py` check `r45.labels`. `STATEMENT.md` §2.1, condition 5. Out of scope and recorded as received: the process (answer 1), Claim U (answers 2 and 4), the gate's bound and its counterexample (answer 5), the share forced to reference conduct (answer 7; `r44.spells` already computes it). `intake/scratch/review45_checks.py` is the day's recomputation. |
| 46 | Appraisals as tracked quantities, each a squared distance from his estimate of what its object warrants; her loss against the reference divided into a cost of misjudging and an imposed cost; a vocabulary; five stated limits. | Q1: the identity is correct and the split is principled as opportunity loss against choice regret; it does not separate deception from coercion as mechanisms (an exaggerated real threat: $\tfrac12+\tfrac12$; an unnoticed cost: $1+1$; an option secretly removed: all opportunity; concealment against a real search cost); availability and access costs need conventions; "cost of misjudging" is too narrow a name, a forced choice of the worse of $(2,1)$ giving $1$ with no mistaken judgment. Q2: pressure knowingly yielded to is on the opportunity side only where yielding is the best available; exhaustion gives the mixed figures with no rating wrong. Q3: dependence on the reference is right for a comparative measure and a defect if the term is read as wrongful interference (a gift honestly refused: $1$). Q4: appraisals are coherent with declared scales and targets; expected error against the outcome differs from distance to his estimate where his act changes the outcome's spread ($1$ against $4$); one fear can raise an appraisal term and a rating term, a matter of weights; the index leaves the means uncharged. Q5: "exactly when" overclaims; a genuine offer can be mistakenly accepted; "a fact" should read "her error about a fact"; limit 4 is false as written (blocking the only route: $1$). Appraisals, the identity and split, and the vocabulary stand with changes; the stated limits as a complete list do not stand. | Every correction is made in `STATEMENT.md` §§9, 10, 13 and 15; the two terms are named *shortfall from the best available* and *lost opportunity*. `run.py` checks `split.*` and `r46.*`. `CS.split_identity`, `shortfall_nonneg`, `CS.Instances.*`, `CS.Appraisal.distance_error_part`. `intake/scratch/split_checks.py` and `review46_checks.py` are the day's recomputation. |
| 47 | The whole statement as it stood at `b3ab79f5`, with paths and declaration names replaced by `[ref]` (`BRIEF-47.md`): internal consistency, each claim against its hypotheses, overclaiming, likely misreadings, the limits. | §1: seventeen conflicts between sections, among them that "degrades her estimates", "manipulation" and a positive index name three different classifications; that the two choice terms are computed from estimated worths where the earlier sections forecast realised losses ($\max_o\mathbb EU_o\ne\mathbb E\max_oU_o$; reference worths $(\tfrac12,\tfrac12)$, then $(1,0)$ or $(0,1)$, she takes the first: $0$ and $0$ against $\tfrac12$ and $-\tfrac12$); that unchanged worths do not give unchanged opportunity once option sets differ; that the forecast identities need one linear expectation, which calibration does not supply; that the horizon is more than a relabelling. §2: every theorem and claim follows from its stated hypotheses, the applications of Claims 3 and M1 to the choice terms only once their coordinates are forecasts of the realised losses. §3: seventeen sentences say more than is established. §4: three likely misreadings. §5: ten limits to add or sharpen. Its section 4 stands; its sections 13, 15 and 17 do not stand; the rest stand with changes. | The table below. `run.py` checks `r47.*` and `cases.*`. `CS.split_expectation`, `CS.Instances.random_worths`, `CS.Appraisal.declared_scale`. |
| audit | The three Lean files against the statement at `b3ab79f5`, statements and not proofs, nothing built or run (`intake/audit/FINDINGS.md`). | 47 declarations of `CD`, `RM` and `CS` faithful and 3 read in `ED`; no headline theorem false as stated in Lean; fifteen findings: six where the Lean is weaker than the prose (1, 2, 5, 6, 7, 8), three where it differs (3, 9, 10), five where a pointer does not establish the claim beside it (4, 11, 12, 13, 14), and eleven passages with no declaration that read as proved (15). | The table below. The docstrings of the necessity declarations and the headers of the three files say what each table checks. |

## Where the statement answers the audit and review 47

Sections are those of `STATEMENT.md`; "limit n" is item n of its section 13.

| audit finding | answered in |
|---|---|
| 1. pay, violation and arm forecasts in $[0,1]$ are assumed | §5, *Prices* (the assumption on the joint prices; one clip to $[-1,1]$); §8.1, *Prices and the charge* |
| 2. no horizon, continuation or history in the Lean | §7, *What these claims are about*; §2.3, *What is observed* |
| 3. the "agrees with the outcome when taken" form of a forecast | §5, the paragraph after *Prices* |
| 4. the necessity examples are finite tables | the preamble's status *Lean, finite table*; §11, column "what is checked"; §8.2, §8.3 items 2 and 4; the docstrings in `CD` and `RM` |
| 5. `ED.Menu` takes a non-negative family | §4, Theorem 1 and the paragraph after it |
| 6. Claim 1's setting | §7, Claim 1; §10, the unresolved appraisal |
| 7. the mean condition in the non-random reductions | §2.4, first bullet |
| 8. calibration of the no-draw cells | §8.1, *Prices and the charge* and (CAL$_0$) |
| 9. the comparator's window | §8.3 item 4 |
| 10. `score_residual` | §7, Claim 2 |
| 11. `harm_bought` and `claims_instance` | §11, *harm bought* |
| 12. what each inhabitant is and is not | §12 |
| 13. the middle term of Claim 3 | §7, Claim 3; §8.2, Claim M1 |
| 14. `learning` covers the fact only; `offer_mistaken` has no rating | §2.4, second bullet; §9, *Instances* |
| 15. passages with no declaration that read as established | a status mark on each: §5 (hovering; cells against acts), §6 (a cell he never takes; the sharp indicator), §7 (Claim 4's example; the sharp version), §11 (selection bias), §2.1 (condition 5's example), §3 (the uncharged act), §8.1 (an independent draw), §8.3 items 3 to 6, §8.4 (the example), limits 6, 12 and 13, §10 (the variance identity; the two unit-weight examples; the scale), §9 (the ranges; the application of Claims 3 and M1; the conventions; the three examples) |

| review 47 | answered in |
|---|---|
| §1: "degrades", "manipulation", a positive index; "honest"; "every listed quantity" | §3 |
| §1: estimated worths in nonlinear losses | §2.4, last paragraph; §9, *In expectation* and *The form computed from estimated worths* |
| §1: unchanged worths and the option set | §2.3, last sentence of *Her choice* |
| §1: an availability fact he can change | §2.2, *Facts*; §9, *An option secretly removed* |
| §1: one linear expectation; the mean condition | §2.4, (LIN) and first bullet |
| §1: the pay forecast's range | §5, *Prices* |
| §1: the test class's multipliers | §5, *Tests*, with what the Lean's closure is |
| §1: the reference as any constant act; a fixed rule against its output | §2.1, condition 1 and the paragraph after the conditions |
| §1: the horizon is more than a relabelling | §7, *What these claims are about* |
| §1: the time index of section 10 | §8.1, *Protocol* ($k$ and $t_k$) |
| §1: the no-(EXCL) example | §8.2, *Without (EXCL)* ($e$ and $\tilde e$) |
| §1: what section 10 supplies to a scorer | §14; §8.4, last row |
| §1: irreversible acts | §14, first paragraph |
| §1: Theorem 2 and the unresolved appraisal | §4, Theorem 2; §10, second bullet |
| §1: examples outside the normalised domain | §10 (`declared_scale`); §9, *Instances*; limit 19 |
| §1: "outside this account by its nature" | §15 |
| §1 and §3: the case test | §16 |
| §2: non-empty option sets, choices within them, the range of ratings | §2.2 |
| §2: the Lipschitz extension's multipliers | §5, *Tests*; §6 |
| §2: an untaken act | §6, *A cell he never takes* |
| §2: Claim 1 needs $\widehat N\ge0$ | §7, Claim 1 |
| §2: the threshold example does not generalise; the existence arguments need a countable family fixed before the outcomes | §5, last paragraph; §7, *The sharp version is false* |
| §2: the selection-bias conclusion is asymptotic | §11, *selection bias* |
| §2: the purchased-harm example changes the weight with the rate | §11, *harm bought* |
| §2: the spell share is a long-run frequency | §8.3 item 5 |
| §3: "his forecasts" | §1 |
| §3: hovering; a hard maximiser | §5, last paragraph |
| §3: the estimator in words; the identity "for every act" | §8.2 |
| §3: finitely many decisions; classes; a rare act | limits 1, 3 and 4 |
| §3: beyond the horizon; charged at the first decision; what accumulates; a harm only while he acts | limits 12, 13 and 14 |
| §3: the fourth row's conditions | §9, after the table |
| §3: the imposed-cost cases as lost opportunity; "nine in ten in each direction" | §16 |
| §4: the three misreadings | the preamble and limit 2; §9 and §10 (*on paper* marks on each application); §8.3 items 1 and 7, §8.4 and §16 |
| §5: forecast coherence; nonlinear losses; measurement and identification; the test class; no existence result; scale and weights; representation of options; precision | limits 8, 9, 10, 11, 7 with §12, 19, 16, and §8.3 item 10 |
| §5: empirical incompleteness; no demonstrated benefit of appraisals | §16 |
| verdict on section 11: the first column as act against reference; one arm observed | §8.4; §8.3 item 1 |

Not taken: review 47 §3 asks that the conditions under which hovering is necessary be
specified for a hard maximiser; the statement says instead that nothing is established for
rules other than the one shown. Review 47 §5 asks for an account of the 30 loose or contested
cases; no figure for them was received, and §16 says its figures leave them out.

## Review 48: the rewritten statement, read whole

`intake/reviews/BRIEF-48.md` is the statement at commit `77289f0c` with paths and declaration
names replaced by `[ref]`; `REPLY-48.md` is the reply, verbatim. Of the six defects review 47
found, it judges four removed and two reduced; every theorem, lemma and claim follows from its
stated hypotheses; sections 4, 6, 11 and 15 stand, the others stand with changes. The dispatching
session made the changes in `STATEMENT.md`:

| review 48 | where answered |
|---|---|
| §1.5, §2: "on paper" defined as reviewed while two marks say "put to no review" | the preamble's definition of the mark |
| §2: calibration "per act" in section 1 against "per cell" in section 5 | §1 |
| §2, §4: indicators said categorically not to be tests | §5, §8.1 (RAND), limit 3: "need not be" |
| §2, §4: zero charges stated pointwise; the offer's condition | §9, after the table |
| §2, §4: the weight `1/(H+1)` for any functional; the functional's range | limit 14; §2.4 |
| §2, §4: "no inhabitant of it has an inexact price" | §12: the inhabitants exhibited have exact prices |
| §2: the variance comparison beyond fixed levels | §10 |
| §2: "no misjudgment" against "degrades her judgment" | §9 |
| §2, §6: a rating term where an option is absent on one branch; a fixed finite family | §3 (new paragraph), Claim 3's summed form, limit 16 |
| §3: (EXCL) for every quantity of the charged family | §8.1 |
| §3: the act-to-cell price construction | §5 |
| §4: "random ... it is not"; "only where ... not random" | §9, limit 9: "need not be" |
| §4: "the coercion-like case" as a consequence | §9: a label by analogy |
| §4: the heading of section 7 | §7's heading |
| §4: "satisfies every hypothesis" of the finite-error example | limit 1 |
| §4: "nothing here protects" | §14 |
| §4: "233 cases with a definite verdict" | §16 |

Not taken: §3 asks that the sharp-selection construction be completed into a full instance of
section 7 (remaining score coordinates and a reference act); the statement keeps it marked *on
paper*. §6 asks for the concrete, the abstract and the existence-argument test classes to be
separated further than §5 and limit 11 do.

