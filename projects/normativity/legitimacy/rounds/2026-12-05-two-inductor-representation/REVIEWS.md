# Reviews of the representation and of the proofs on paper

| review | date | what was read | reply | brief |
|---|---|---|---|---|
| 61 | 2026-12-06 | `REPRESENTATION.md` as signed off, `intake/REPRESENTATION-amendments.md` and `READING.md` §9, identifiers replaced by `[ref]` | `intake/reviews/REPLY-61.md` | `intake/reviews/BRIEF-61.md` |
| 62 | 2026-12-06 | `EXISTENCE.md`, `BALANCE.md` and `ONEOFF.md` as of commit `caccb491`, identifiers replaced by `[ref]` | `intake/reviews/REPLY-62.md` | `intake/reviews/BRIEF-62.md` |
| 63 | 2026-12-06 | `EXISTENCE.md`, `BALANCE.md` and `ONEOFF.md` as of commit `f87ed325`, the texts repaired after review 62, identifiers replaced by `[ref]` | `intake/reviews/REPLY-63.md` | `intake/reviews/BRIEF-63.md` |
| 64 | 2026-12-07 | `USEFULNESS.md` as the fifth follow-up left it (two estimates and a test; §§4A to 4C not yet written), the repaired passages of `EXISTENCE.md` §§5 and 6, and the proposal for one estimate with a price-weighted lemma, identifiers replaced by `[ref]` | `intake/reviews/REPLY-64.md` | `intake/reviews/BRIEF-64.md` |
| 65 | 2026-12-07 | `USEFULNESS.md` §§4A to 4C and `NOCOVERAGE.md` as the sixth follow-up left them, with a statement of the setting and of the kind of result wanted, identifiers replaced by `[ref]` | `intake/reviews/REPLY-65.md` | `intake/reviews/BRIEF-65.md` |
| 66 | 2026-12-07 | `TWOINDUCTOR.md` as the seventh follow-up left it, with a statement of the setting, identifiers replaced by `[ref]` | `intake/reviews/REPLY-66.md` | `intake/reviews/BRIEF-66.md` |
| 67 | 2026-12-07 | `RESULT.md` as the eighth follow-up left it, with the findings of the earlier reviews, identifiers replaced by `[ref]` | `intake/reviews/REPLY-67.md` | `intake/reviews/BRIEF-67.md` |

Review 61 is an outside design review. It read the brief only and certifies no theorem number
and no library interface. It keeps the record-based representation. "R" below is
`REPRESENTATION.md`; "Lean" is `lean/Workspace/Deference/Contrib/CalledOffBet.lean` and
`CalledOffLearner.lean`, registered in `VERIFICATION.md`.

Review 62 is an outside mathematical review of the three proofs on paper. It read the brief
only: it did not check the cited paper's numbering, wording or hypotheses, nor any library
declaration. Its judgment: the core of E1′ is a sound causal existence construction needing
modest repairs; the application to the test traders was not complete; the argument of
`BALANCE.md` is sound; the passage to the unending horizon in `ONEOFF.md` is sound, its
computability example wrong and one remark false. "E", "B", "O" below are `EXISTENCE.md`,
`BALANCE.md`, `ONEOFF.md`.

Review 63 is a second outside mathematical reading, of the texts that answer review 62, under
the same restriction: the brief only, no paper wording, no library declaration. Its judgment:
Theorem E1′ (a) has a convincing, self-contained proof; part (b) needs its schedule convention
stated; Proposition 4's construction works under its intended structural assumptions; the
sufficient condition under the family table was too weak and the corollary's hypotheses too
few; no hole in the probability theorems of B, whose application stays conditional on the
identifications and the execution law; no hole in Theorem O or the non-computability
arguments of O, with an effectiveness qualification. The texts that answer it have been read
by nobody outside. What neither reading checked: the paper's numbering and wording; every
library declaration, the node counts and witness implementations among them; the
field-by-field correspondence of E §6.

Review 64 is an outside mathematical review of the usefulness statements, under the same
restriction. Its judgment: Theorem U's inequality is sound under its stated hypotheses, and
Proposition 2 is correct for the samples it defines; the weighted lemma is a sound target whose
trader hypothesis has to be explicit; the proposed passage from the weighted sample to the
exploration sample needs the score to be independent of the exploration label, and fails
without it for one plan with exact forecasts; a design that assigns the label after the score
settles meets that condition. The sixth follow-up, which did not have the reply, reached the
label condition and that design independently (U §4B, (LB)). "U" below is `USEFULNESS.md`. The
texts that answer review 64 have been read by nobody outside.

Review 65 is an outside mathematical check and design review of the usefulness statements with
one estimate and of the one-off event with no coverage assumption, under the same restriction:
the brief only, machine-checked statements taken as reported premises. It found no hole in a
statement registered from Lean. Its judgment: the weighted lemma, Lemma T, the label assigned
after the score, Theorem U1, Proposition V in outline, the kernel surgery theorem with the
class bound and the forcing of the reference act, the argument that being a market does not
help, Theorem P, Proposition R and Proposition C stand; a claim about the difference of two
probabilities was wrong; Proposition U1′ needs the calibration and record hypotheses in its
statement; the deterministic examples do not satisfy the law of the draw; nothing shows (W) to
be the weakest sufficient assumption; the passage to a kernel needs an explicit assumption on
the information interface. `intake/REVIEW65-corrections.md` lists the corrections as the
dispatching session took them from the reply. "N" below is `NOCOVERAGE.md`. The texts that
answer review 65 have been read by nobody outside.

Review 66 is an outside mathematical reading of the statements that assume the principal is a
market, under the same restriction: the brief only, machine-checked statements taken as
reported. It found no statement registered from Lean wrong. Its judgment: the delayed coupling
is a legitimate use of the uniform existence theorem; P1 has the right algebra and trading
argument; the sequence-level deductions of T2 and P4 follow from their hypotheses; the passage
from those statements to claims about markets and designs needed repair in six places
(rounding, leakage through the choice to be silent, aggregate against pointwise charge, the
orientation of the forecast conditions, P1 on price-dependent questions, scope). "T" below is
`TWOINDUCTOR.md`; "RES" is `RESULT.md`. `intake/REVIEW66-corrections.md` lists the corrections
as the dispatching session took them from the reply. The texts that answer review 66 have
been read by nobody outside.

Review 67 is an outside final read of `RESULT.md`, the assembled statement, with a statement
of the purpose and of the framework it extends, under the same restriction. It found no
statement registered from Lean wrong. Its judgment: the conditional core is useful and the
document's candour about limits is its strongest feature; it was not yet fit to stand as a
self-contained statement, because some theorem statements and "In words" lines said more than
is established, some hypotheses were named and not stated, and three protocols were presented
as if they were one adviser. `intake/REVIEW67-corrections.md` indexes the reply. `RESULT.md`
was rewritten in answer; that text has been read by nobody outside.

## Review 67: each finding and where it is answered

Numbers are those of `intake/REVIEW67-corrections.md`; the reply governs.

| item | finding | answered in |
|---|---|---|
| A1 | the restrained rule against the mixed rule; T1 is for the restrained rule; `a'` any sequence of admissible alternatives; the score family calibrates the selected proposal on the executed sample; T1 (a) is in terms of his estimates of the reference plan and gives a fixed tolerance only with a lower bound on them | RES §2 (protocols i, ii); §3 *Built in*; §4.1 T1, hypotheses, the sentence after the display, *In words* (a); §4.6 row *a fixed authority tolerance*; `run.py`, `r67.authority` |
| A2 | the lemma must state what connects the bets to the forecast error; "In words" is vanishing signed mean error | RES §3 *A test family and its traders*, the rows *settlement and consistency* and *approximation conditions* (what `Bet.Hyp` and `TBet.Hyp` assume: floors with bounded partial sums, mesh error tending to zero); §4.1 *The lemma* |
| A3 | E1′: admissible stage sequences; fully specified causal generation rules; whether the prefix includes the day; the heading | RES §3 *Admissible stages*; §4.2 heading and Theorem E1′. **Taken with one difference.** E1′ (a) is proved along *every* nested stage sequence (`EXISTENCE.md` §2), and holds emptily where a stage is inconsistent; the statement keeps that quantifier and says that the forecasting conclusions use it along admissible records, and that preservation of admissibility by the generation rules is a hypothesis on the environment. Restricting the quantifier to admissible sequences would state less than is proved. The prefix is the sequence `(D_1, …, D_n)`, whose length is the day |
| A4 | Theorem B: for each fixed sequence, and simultaneously for a countable family | RES §4.2 Theorem B. `BALANCE.md` already stated it so (its head, *Almost surely on an event*; §2); only the assembled statement's paraphrase was wrong |
| A5 | "Together": the full hypothesis list; pathwise non-exploitation apart from the probabilistic balance | RES §4.2 *Together* |
| A6 | Theorem P: conditional expected rise; non-negative integrable potentials; a separate symbol for the event charge; the initial term for a random start; "In words" must not call the initial potential her exposure under the reference plan; the posterior variant needs coverage along the run under a stated measure; "ever" needs all later transitions covered | RES §3 row *the event certificate*; §4.3 Theorem P, *The posterior variant*, *"Ever"*; `NOCOVERAGE.md` §4 (b) *Still assumed* (1); `ONEOFF.md` §1 *What "ever" rests on* |
| A7 | certification error: the undercharge displayed; bounds uniform in the horizon; the first by stopping; two sufficient conditions, no weakest | RES §4.3; `NOCOVERAGE.md` §5 |
| A8 | Theorem N: a bound limits the probability of executing an affected pair, a positive bound allows rare departures; the deterministic corollary at positive-probability histories; no protocol has a non-trivial bound over unrestricted environments | RES §4.3 Theorem N; `NOCOVERAGE.md` §2 *Deterministic rules*, *No bound over unrestricted environments*; `REPRESENTATION.md` §5 N4 |
| A9 | non-exploitation alone does not certify the drift inequality; not "his market cannot supply the certificate" | RES §2 table, row *the event gate*; §4.3 *Being a market*; `NOCOVERAGE.md` §3, §5; the note of `gate.partial-coverage-bound` |
| A10 | Lemma W: the normalisation displayed | RES §4.4 Lemma W |
| A11 | U1: (D), (G), (LB) as mathematical conditions; `m` finite, `0 < p < 1`, the complement of the labels, the draw executed, score settlement; execution is not progress | RES §3 row *(D), (G), (LB)*; §2 *Notation and domains*; §4.4 Theorem U1; §7 *Useful progress*; `USEFULNESS.md` §4A, §6 N3 |
| A12 | the ask-first family: zero charge needs forecasts explicitly identified by communication; the construction must show they remain forecasts of the testing events; (PE) includes the eventual resolution; relative invariance; U1 applies if its remaining hypotheses hold | RES §3 rows *forecasts by communication* and *(PE)*; §4.4 *The ask-first family*, four claims; `USEFULNESS.md` §1, §5. **The compatibility obligation is stated as open and filed** (item 199): item 189 did not hold it |
| A13 | the untried communication: no empirical calibration requirement for a testing event that never occurs | RES §4.4 *The limit*; `USEFULNESS.md` §6 N1, N3; `REPRESENTATION.md` §§2, 4 |
| A14 | P1: vanishing average squared error on the publication episodes, no pointwise claim | RES §4.5 P1 *In words*; T §2 |
| A15 | T2: the per-stake hypothesis restored; "nothing she can do exposes it" removed; P4 needs neither the constraint nor a choice rule | RES §4.5 T2 conclusion (3) and *In words*, P4; T §3 item 6, §4; `run.py`, `r67.stake` |
| B1 | three protocols, not one adviser; the general condition for combining a gate with a theorem; an item for the composition theorem | RES §2 *Three protocols, stated as three*; each theorem's heading names its protocol; §7 *Composition*; **item 198 filed** |
| B2 | the gap to the framework: `V` a bounded recorded evaluation, no legitimacy predicate, `λ > 1` against `λ > 1 + δ` | RES §1 *The gap to the framework*; §7 *Legitimacy*, *A fixed authority tolerance*. No predicate is defined (`DECISIONS.md`, `2026-12-05--design-theorem-exploration-rulings`, rule 8); the gap is queued in `DECISIONS.md`, *Awaiting the author* |
| B3 | the headline and ceiling; "inspired by logical induction"; the guarantees have different forms | RES §1, the reply's wording |
| B4 | the replacements of the §2 table; "no explicit upper bound on adviser capability" | RES §2, every row the reply lists, and the sentence after the table |
| B5 | every individual claim labelled separately; the dependency rows corrected, with rows for E1′ and the pair; frequency apart from outside randomness; "the reader-facing statement" | RES §4.6 (forty-four rows); §5 (fifteen rows); *Standing* |
| B6 | §6 as nine obligations; §7's twelve additions and the sentence on what holds at each episode | RES §6; §7 |
| B7 | notation: distinct symbols for the two charges and for the score and Theorem N's set; domains; averages before the first sample; days against episodes; plan execution against act execution; the no-label-effect assumption | RES §2 *Notation and domains* (`c_k(x)` and `b(p, a)`; `S_k` and `𝒯`), the row *episodes and days*; §3 row *no effect of the label* |
| — | four additions near the beginning (three protocols; the probability measure of each statement; every hypothesis displayed; the contribution towards the framework) | RES §2 first paragraph and *Probability*; *Standing*; §1 |
| — | what a reader would misunderstand (twelve inferences) | RES §7, one bullet each or merged: *Deployment-wide loss protection*, *The deployed continuation*, *Useful progress*, *Conditional and subgroup harm*, *Effects beyond the window* (for (PE)), *The principal as a market*, *An actionable one-off bound*, *Composition* |
| — | editorial: reduce provenance clutter and give one compact overview | **taken in part.** The status lines in §4 no longer carry the review history, which is in §4.6; no separate overview section is added, §2's first paragraph and §4.6 serving. The repeated "the the proof assistant" was in the brief's substitution of identifiers and not in the document |

## Review 66: each finding and where it is answered

Numbers are those of `intake/REVIEW66-corrections.md`; the reply governs.

| item | finding | answered in |
|---|---|---|
| stood | the recursion on (day, step) with the uniform existence theorem; the one-day delay; P1's identity, gains and settlement accounts; the sequence-level deductions of T2 and P4; that calibration cannot give "the unconstrained maximiser proposes silence"; no appeal to an unadvised principal | no change |
| 1 | Theorem C takes admissibility of the generated stages as a hypothesis; what the coupling theorem does not show; computational circularity against semantic dependence; independence of ledger atoms against a formal link | T §1 *Admissible generation*, Theorem C, *What Theorem C gives, and what it does not*, *Consistency of the ledger and report atoms*. As with review 67's A3, conclusions (iii) and (iv) are kept for every total causal system of rules, where they hold emptily on an inconsistent record, and admissibility is named as what every later statement uses |
| 2 | P1: what her class must contain; membership a separate representation lemma; "nothing is assumed of him" narrowed; P1 controls disagreement and is a reception guarantee; the weighted extension | T §2 Theorem P1 (the paragraph after the displays), *What P1 is*, *What her class must contain*, *A weighted extension, not proved here*; RES §4.5 P1. The weighted extension is recorded as the review's remark and proved nowhere |
| 3 | (K) does not follow from accuracy of his underlying price under downward rounding; the mesh condition; publication is selected after his price; the known-answer argument | T §3 (K); `run.py`, `r66.rounding`, `r66.evaluation-known-answer-selfref`. The known-answer argument is written in two sentences from the reply and is in no declaration: `Quest.Hyp.knows` is the average form |
| 4 | (G) gives proposal of silence only for two plans; item 5 is an aggregate obstruction; how execution inherits a constraint on proposals | T §3 item 4, item 5, *How a constraint on proposals reaches what is executed*; the docstrings of `Sample.excluded` and `Sample.proposes`; `run.py`, `r66.aggregate` |
| 5 | the one-sided forecast conditions displayed with their orientations; charge control of sampled worsening as a statement that assumes nothing of her | T §3 (L), with (L-s), (L-0), (L-b); *Item 5 is one use of a statement that assumes nothing of her*; RES §4.1 *Charge control of sampled worsening*; the docstring of `Sample.worsening_ge`; `run.py`, `r66.orientation`, `r66.charge-control` |
| 6 | (PR) is report-orthogonality, not pseudorandomness; the information condition on silent occasions; the decision to stay silent must not leak the answer; the silent sample must be recognisable | T §3 (PR), (H½), *What the two sides of the example are*. The label (PR) is kept, with the new name |
| 7 | item 6 is an average-gain statement, not a form of non-exploitation | T §3 item 6 and the last bullet of *What the two sides of the example are*; the docstrings of `Sample.no_gain_silent`, `Sample.no_gain_pub` |
| 8 | P4 is an observed comparison, descriptive; the evaluation gap tends to 1 | T §3 item 2, §4; the docstring of `Quest.Hyp.P4` |
| 9 | self-reference: P1 applies to price-dependent questions; (K) is impossible for the adversarial one; she may do better than his number; the domain stated positively | T §5 *Self-reference*; §3 *The domain* |
| 10 | scope: necessity in this example; the witness shows joint satisfiability of sequence-level assumptions; one coherent market-level specification owed; whether the report's encoding is exact; bounded lag against "eventually resolves"; averages; a principal weaker by class | T §3 *One coherent specification is still owed*, *What the example shows, and its scope*, the witness; §1 *What is published, and when*, *What is not shown of the classes*; §6. **The specification is not written**: it is stated as owed and held by item 197. Whether her report's encoding is exact is stated as not fixed |
| 11 | the central claim to use | T head, *What the statements are* |

## Review 65: each finding and where it is answered

| document | finding | answered in |
|---|---|---|
| U | Lemma W's conclusions by side: one side gives a one-sided bound of order $o(n)$, both sides give $o(n)$ | U §4A, Lemma W, *The conclusions, by side* |
| U | the trader-class inclusion is unproved on paper: uniform bounds on building the feature, its encoding and the tolerance schedule are needed | U §4A, end of the paragraph *What is asked of the weight*; §4B, *On $G_{\rm market}$*; §8. **Not closed** (item 189) |
| U | the odds as one expression for any finite menu, with the reciprocal's floor | U §4A, after the exploration odds |
| U | Lemma T: an increasing filtration and a fixed lag; (T3) with $\mathcal G_k=\mathcal H_k$ and the tower property, no assumption on when the act is recorded | U §4B, Lemma T and (T3) |
| U | $c_0>0$ and the bounds on $S_k$ and $g_k(y)$ in the statement of Theorem U1 | U §4B, Theorem U1, first sentence |
| U | the label construction stated exactly; the lag covers settlement and the label draw; equality of conditional means suffices; the label is retrospective | U §4B, (G), (LB), *The label assigned after the score* |
| U | the sharper bound $(1-p)\bar\varepsilon+p\,c_0$ from a decomposition over ordinary and exploration episodes | U §4B, *The sharper bound*: proved on paper; in no Lean declaration |
| U | probability qualifiers: a deterministic theorem on runs meeting the hypotheses; one null set for the finite menu; "surely" only for what the construction or the assumed market theorem supplies | U §4B, Theorem U1, *For the run*, and the paragraph after its proof; §4, the table's first row |
| U | the comparison is with proposing $x$ on sampled actual histories under the deployed policy, not with always proposing $x$ | U §4B, Theorem U1, *In words*; §8, first item |
| U | the example for the need of (LB) is a fixed period and does not satisfy (D) | U §4B, *(LB) is needed for this form*: a random construction, and the fixed period kept as an arithmetic illustration (`run.py`, `wb.label`) |
| U | Proposition U1′ is not under (D) and (G) alone | U §4B, Proposition U1′, first sentence; the value of $\tilde\varepsilon$ for deterministic tolerances |
| U | Proposition V's full statement; it compares limits superior | U §4C, Proposition V, *Hypotheses* and *Conclusion* |
| U | the block example is no instance of the draw, and tolerance $0$ leaves the choice distribution undefined | U §4C, *The difference of running averages fails*: a random construction with $p_k=2^{1-j}$ on block $D_j$ and a tolerance in $(0,\tfrac1{10})$; the fixed schedule kept as an illustration (`run.py`, `wb.vanish`) |
| N | **incorrect:** the surgery bound is no lower bound on the difference of the two environments' event probabilities | N §3, first paragraph and *What the argument does not bound* |
| N | "closed under no surgery" is too broad; no pointwise cap is forced | N §2, *The restriction shown necessary* |
| N | an absolute bound over all kernels fails even for the reference policy | N §2, *The reference plan must be made a safe fallback* |
| N | the quantifier order of non-exploitation; do not say what a market can only provide | N §3, first paragraph and *What is not claimed of markets* |
| N | the causal realisation needs logical admissibility, causal admissibility and semantic fidelity; the timing of the event and its literal; the factor $2^{-c}$ | N §2, *What the causal reading needs: three things*; *"Agrees on everything revealed"*; N4 (as proved) |
| N | the passage to a policy-independent kernel assumes an information interface; this is where an embeddedness assumption enters | N §1, *Between them: the information interface*; §7 |
| N | randomised protocols: hazards conditional on survival and the public history; a deterministic proposal rule need not give a deterministic executed act; a guarantee from a start forces later behaviour through reach probability | N §2, *Randomised rules*, *Deterministic rules* |
| N | Proposition C: a start that has not completed the event; the second-order claim as two inequalities | N §2, Proposition C and *Up to second order, exactly* (`run.py`, `nc.caps`) |
| N | foresight: sound upper bounds and a budget; a threshold alone is insufficient | N §4 (a), *Verdict* |
| N | Theorem P: finite integrable potentials, non-negative charges, an expected budget suffices; the prose on computation, fixed charges and the certificate's source was too strong | N §4 (b), after the proof, and *Still assumed* (3) to (5) |
| N | precedent: exchangeability is a model assumption; the positions and any selection must be covered; the bound is ex ante; "Theorem P does not apply" is too broad | N §4 (c), (X), *The bound is ex ante*, *Is it coverage?* |
| N | (W) is not shown weakest; a fixed potential, soundness at executed pairs, proof by stopping; a second certificate by expected undercharging; unrestricted potentials encode the conclusion | N §5, retitled: (W), (EU), their proofs, *No weakest assumption is established* (`run.py`, `r65.undercharge`) |
| N | embeddedness is reduced, not eliminated | N §5, *Embeddedness: reduced, not removed* |
| U, N | the notes do not establish the design theorem: that the protected judgments capture what she has reserved, that admissible plans preserve her ability to exercise it, that the menu contains useful plans | no change to U or N; stated in `RESULT.md` §7 |

## Review 64: each finding and where it is answered

| document | finding | answered in |
|---|---|---|
| U | the catastrophe gate must constrain ordinary selections; a comparator must be exploration-eligible, not only admissible | U §3, *The gate binds every execution*; Theorem U; the table's row on balance; Proposition 2 |
| U | $\rho_n$ is the total non-ordinary share; the table's inequality for $\bar\rho$ pointed the wrong way | U §4, the definition of $\rho_n$; the table's last row |
| U | the forecasts used in Proposition 2 must be bounded; an unclipped ratio can exceed one on an incoherent market | U §4, *The bounded forecast convention* |
| U | "best act" keeps its sampled meaning, the maximum inside the $\limsup$ | U §5, Corollary F |
| U | Proposition 2: $s_k$ need not be predictable; the normalisation by the selected count | U §4, Proposition 2, second sentence; its proof already normalises by $N_n$ through `BALANCE.md` Lemma 3 |
| U | (PE) is a condition on the loss, stronger than "the judgment was expressed before execution"; measurability before the coin is a separate assumption | U §1, (PE) and (PE⁺); §2 |
| U | the literal message being the same is not enough; approval of a menu is a matter of authority | U §1, *The communication must be the same to her* |
| U | forecasts per communication for a communication other than the reference one need their own calibration conditions and families | **not taken further:** U §1 defines them conditioned on $\mathrm A_k\wedge\mathrm{Com}^m_k$, a family of the lemma's form; no theorem here uses them (U §6, N1; §8) |
| U | N1 supports an impossibility claim about the displayed hypotheses only | U §6, N1, reworded |
| U | N3: "every hypothesis is met" and "a positive ordinary share is what Theorem U needs" are too strong | U §6, N3, both sentences reworded |
| U | N2's arithmetic is correct; it is an instance of sequences | U §6, N2 (unchanged; `run.py`, `use.pooled`) |
| E | a finite collection of fixed shifts; an argument for one rule and three families does not cover another | `EXISTENCE.md` §5, the two paragraphs around the family table |
| E | the corollary's sure, on-$G_{\rm rec}$ and almost-sure parts are correctly separated | no change |
| U | the weighted lemma: continuity of the weight is not enough; the weighted traders are further families, to be named among those assumed unexploited, with membership in the class shown | U §4A, Lemma W (*What is asked of the weight*: a feature of rank at most the forecast day, value in $[0,1]$; proved in Lean under non-exploitation of the weighted traders, `weighted_unbiased`); U §4B, *The families assumed unexploited*. Membership is argued, checked by nothing (U §8) |
| U | **the principal gap:** conditional odds given the plan put forward do not give the transfer; the score must be independent of the label | U §4B, (LB), with the design that draws the label after the score; the instance *(LB) is needed for this form*; Proposition U1′ without it |
| U | the continuous rule holds for a fixed menu admissible at every episode with $\varepsilon_k>0$; a uniform draw from a varying admissible set has another probability | U §4A, *The mixed rule*; §4B, *The families assumed unexploited* |
| U | a shorter proof from pooled calibration and exploration calibration; the bound $(1-p)\bar\varepsilon+p(1-\tfrac1m)c_0$ | **not proved here:** U §4B, *A sharper constant*; it needs the pooled lower-side traders, which Theorem U1 does not assume |
| U | a vanishing exploration share: the difference of running averages fails; a comparison with an inverse-probability-weighted sample under a schedule $p_k\asymp k^{-1/2}$ | U §4C: the failure by another instance, and Proposition V, a comparison weighted by $p_k$, in outline. **Not taken:** the reviewer's inverse-probability-weighted benchmark and its schedule, which is a further target |
| U | limits: samples of the actual history, no rate, the score is not welfare, authority is not established | U §8 |

## Review 63: each finding and where it is answered

| document | finding | answered in |
|---|---|---|
| E | (D3) does not require the forecast schedule to be strictly increasing; non-forecast days; rules total and single-valued | E §1 (D3), the three sentences before *An environment* |
| E | $\lambda_\tau\in(0,1]$ uses finite support | E §3.1, Lemma B, *Day $\tau$* |
| E | "least integer above" must mean strictly above | E §3.0, the definition of $C_n$ |
| E | the three structural facts must be part of the fixed family data | E §5, (S1) to (S3), each a declaration of the Lean file (`TBet.d_strictMono`, `spaced`, `Acct.eWealth`) |
| E | (R1) gives the index from the day; recovering earlier forecast days is an omitted step | E §5, emitter step 0, and *Work* in the bounds |
| E | intermediate expressions on work tapes | E §5, first sentence of the proof |
| E | $\nu$ is unique on the union of the designated atoms | E §5, (R4) and the sentence after it |
| E | the clock is independent of $D$ and $P$, inadmissible observations included | E §5, end of the proof |
| E | the exact constants could not be verified and are unnecessary; the output bound is polynomial | E §5, *Encoded output*, and the paragraph after the proof |
| E | **a gap in a stated application claim:** time polynomial in $d_{k+s}$ is not time polynomial in $d_k$ | E §5, the paragraph under the family table, replaced; R §1 *Her protected judgments* |
| E | the sure part's rows on thresholds and ranges do not follow from (E-a) to (E-c) | E §1, sentence after (E-e); E §6, *The record event* $G_{\rm rec}$ |
| E | accurate recording does not impose the execution protocol | E §1 (E-e); E §6, *The laws `Learner` asks of execution*, read from the fields `sA_runs`, `sR_ref`, `sA_ne` |
| E | the corollary's hypothesis and conclusion structure | E §6: sure part, the part on $G_{\rm rec}$, the almost-sure part on $\{N_n\to\infty\}\setminus Z$, no common null set |
| E | the field-by-field correspondence is not the only remaining issue | E §6, last paragraph; §7, rows *test traders* and *corollary*. **Not closed:** the correspondence itself is a claim requiring inspection |
| E | the day translation of the error allowance as one equation | E head, second paragraph |
| E | canonical encodings and an ordering of sentences for the rational search | E §1 (C), *Price search* |
| B | "the third" way the proof could break is not exhaustive | B §5, first paragraph |
| B | the count of executed proposals rests on the execution implication | B §2, corollary, last sentences of its second paragraph |
| O | a zero-likelihood convention must be effective | O §2, item 1 |
| O | why the reference reachability function is the *least* potential | O §2, item 2, *Why least* |
| O | the value determines the halting bits | O §2, item 2, second example |
| O | accumulated spending starts rational and is updated by rational charges | O §2, item 3 |
| O | the countable-mixture bound still needs the threshold definition checked | O §2, item 5 (not treated); O head |
| E, B, O | library correspondence claims are distinct from the arguments supplied | the *Standing* paragraph of each; E §8, last item |

## Review 62: each finding and where it is answered

| document | finding | answered in |
|---|---|---|
| E | computability is relative to the finite input, not the completed run | E §2, last paragraph |
| E | the output representation needs an explicit encoding | E §1 (C), *Encodings* |
| E | the empty prefix needs a value | E §1 (C), *The empty prefix*; (D1) |
| E | part (b) needs total causal rules for proposal, selection, execution, history extraction and record generation, and a fixed realisation of the outside inputs | E §1 (D1) step 2 and step 5, (D3), (D4); Theorem E1′ (b); §3.5 (b) |
| E | a pathwise statement supplies no probability model | E §2, last paragraph; §4, check 7 |
| E | consistency is unnecessary for the conclusion and necessary for its meaning | E §2, after the theorem |
| E | Lemma 1 should claim agreement along the fixed run, not syntactic or off-run equality | E §3.4, Lemma 1 and the sentence after it |
| E | the price-selection bound, independently of the citation | E §3.3, Lemma P |
| E | the cumulative-budget property must be proved, by the first violation; exploitation preservation likewise | E §3.1, Lemma B, before Lemma 2 |
| E | Lemma 2 concerns fixed holdings and continuations of the given prefix | E §3.1, after Lemma 2 |
| E | inconsistent stages | E §3.1, after Lemma B; §2 |
| E | the finite propositional skeleton, the support of earlier holdings included; no first-order question | E §3.1, *The finite scan* |
| E | an effective syntactic bound $C_n$; the tail coefficient | E §1, $\beta$ and (N); §3.0; §3.2 |
| E | the norm must bound absolute world value, cash included | E §1, (N) |
| E | what the wealth argument uses of the sequence of traders, as against what the effective construction needs | E §3.4, closing paragraph; §3.5 |
| E | justify the rearrangement of the weighted sums | E §3.4, Lemma 1 (c) |
| E | the conventions for the computability of $\Lambda$: encodings, clocks, malformed and forbidden queries, charging and interrupting, validation and bounding, search order | E §1 (C); §3.5 |
| E | "a trader performs no arithmetic on prices" is false of the class | E §4, check 5 |
| E | Proposition 4 does not follow from (R1) to (R4): meshes must be computable, not only bounded | E §5, (R2) |
| E | the shifted mesh needs a bound in the trading day | E §5, (R2); R §1 *Her protected judgments* |
| E | constructor counts are not encoded lengths | E §5, proof of Proposition 4, *Bounds*; node counts in `run.py`, `ex.nodes` |
| E | truth values must be unambiguous and efficiently recoverable; a Boolean evaluation procedure | E §5, (R3), (R4); §1, sentence after (E-d) |
| E | an explicit rank check on the wealth factors | E §5, proof, *Rank*; `run.py`, `ex.rank` |
| E | the replacement statement of Proposition 4, proved by the emitter's loops | E §5, Proposition 4 |
| E | (G2): one forecast schedule, or decoding and bounds per schedule | E §5, sentence after the proof (each family has its own schedule in the proposition); Corollary 5 is for one schedule |
| E | the normalised-score thresholds must be in the record | E §1 (E-b); §5, after the table; R §1 *The score* |
| E | Corollary 5 stays conditional; its sure and almost-sure conclusions separate; bounded tolerances | E §6 |
| E | the field-by-field correspondence could not be verified | **not closed.** E §6, last paragraph, and §7, last row: it is a reading of the Lean definitions |
| E | the confidence table, row by row | E §7 |
| B | chronological order does not imply fairness | B §1, after (H2); §5 |
| B | "fixed before the proposal" is stronger than measurability, and is not what the proofs use | B §1 (H1); §5, second paragraph |
| B | the smaller-filtration remark needs extra hypotheses | B §5, *Another filtration* |
| B | the measurability argument gives a function of the prefix, not its identification with the library forecast | B §2, *The measurability the forecast needs*; §6, last item |
| B | the null set depends on the environment and the weight sequence | B head, *Almost surely on an event*; §6 |
| B | the meaning of "almost surely on the event" | B head, *Almost surely on an event* |
| B | the other execution count needs its exact definition | B §2, corollary: `hP` counts the episodes in which his proposal is executed; `sA_runs` makes every sampled A-start one, so `hA` gives `hP` |
| O | the base cases of the identification | O §1 (O2) |
| O | uniformity: one protocol, candidate-set rule, potential, charge and budget for all horizons | O §1, *Setting* |
| O | the supermartingale remark is false | O §1, *Beyond finite sets* |
| O | the halting example does not show the potential uncomputable, and does not link to a zero charge | O §2, item 2, the two examples; the claim about a zero charge is not made |
| O | rational kernels must be effectively given; zero-denominator conventions | O §2, item 1 |
| O | lower semicomputability needs effective finite-horizon data; restart at null histories | O §2, item 2 |
| O | an admissible potential is not yet an executable gate; a certificate may be constructed | O §2, item 3 |
| O | the finite-state claim is too broad | O §2, item 4 |
| O | a countable mixture gives no algorithmic extension | O §2, item 5 |

## Review 61: each finding and where it is answered

| answer | finding | answered in |
|---|---|---|
| 1, first | the existence claim used the completed record as an oracle, which can be asked about future coin tosses; use a filtration and a causal interface | R §1 *Language and record*, *He cannot predict it*; R §5 E1′; R §4 obstacle 8 |
| 1, second | each forecast must be conditioned on the sample it is tested on: (L1) pooled proposed and forced runs of the reference plan; (L2) used an R-conditioned forecast on A-starts where the reference plan was proposed | R §1 *His estimates* (conditions $\mathrm{Exec}_k\wedge\mathrm{Prop}^x_k$, $\mathrm A_k\wedge\mathrm{Prop}^x_k$, $\mathrm R_k$) and *The schedule* (a stretch starts only where the proposal is not the reference plan; proposed, read by no reviewer); R §2 rows (L1) to (L3); tested in Lean by `Learner.T1` |
| 1, second | a substantive condition that the label changes nothing except through conduct | R §1 *No effect of the label*; R §5 T1 (vi), a hypothesis on the record |
| 1, third | an arbitrary preassigned record need not agree with the adviser built from it; existence must be for a causally generated interaction | R §1 *Language and record*; R §5 E1′ |
| 1, fourth | state the guarantees separately: forecast restraint, asymptotic authority and performance, sampled judgment protection, listed-event safety | R §3 (b) *Adopted*; R §5 T1 and T3′ are separate statements with separate hypotheses |
| 1, fourth | an explicit map from the conditions to a legitimacy predicate | **not taken.** The statement keeps its own terms and does not reintroduce a predicate of legitimacy (`DECISIONS.md`, `2026-12-05--design-theorem-exploration-rulings`, rule 8) |
| 1, fifth | the probabilistic safety layer is an additional model, not a consequence of logical induction; the proof order | R §5 T3′, first sentence; R §6 |
| 2 | the portfolio's cost $e=a-cb$, $0\le e\le\eta+(a-b)_+$; the net gain; "both directions favourable" is false | R §1 *Conditional forecasts*; Lean `gain_up_eq`, `gain_down_eq`, `cost_bounds`; checked in exact arithmetic by the round's `run.py` |
| 2 | incoherence handled by a separate continuous arbitrage trader, giving $\sum(a_k-b_k)_+<\infty$ | **replaced.** The buying side carries a continuous gate and pays at most $2\eta_k$ at any prices (Lean `gate_cost`, `gain_ge`), so no summability of the incoherence is needed and the test class has no arbitrage trader. The arbitrage trader's two inequalities are checked in `run.py` |
| 2 (a) | bounded delay by $B+1$ settlement accounts, each sequential, combined | Lean `TBet.Hyp.sum_le` (accounts `k mod (lag + 1)`), `Acct.Hyp.sum_le`; R §1 *Time*, §6 step 1 |
| 2 (b) | recorded truth must be in the deductive process by settlement; the process consistent | hypotheses `settled` and `consistent` of `Bet.Hyp` and `TBet.Hyp`; R §5 T1 (i) |
| 2 (c) | flooring and finite-time incoherence need the costs accounted | the gate, as above |
| 2 (d) | a quantity in $[0,1]$ by one aggregate threshold portfolio, not a bet per threshold; the threshold family efficiently generated | Lean `TBet` and `menu_unbiased`; R §1 *Her protected judgments*. Efficient generation is not treated in Lean: the theorems assume non-exploitation |
| 2 | a finite menu by the lemma per slot, combined | Lean `menu_unbiased` |
| 2 | discontinuous choice is compatible with the lemma when the chosen event is recorded and is the event conditioned on | R §1 *His estimates*; R §4 obstacle 6 |
| 3 | replace E1 by a causal existence target; the list of checks | R §5 E1′ and its seven steps; R §3 (a) |
| 3 | a computable closed example does not discharge existence; existence against one class does not give a larger one | R §5 E1′, *Standard* and last sentence of the statement |
| 4 | $1/\pi_k(\mu^\ast)$ is a supermartingale in general; the sharper Ville bound | R §5 T3′, the coverage rule; the fixed-threshold and relative-threshold bounds are checked on an example in `run.py`. The sharper bound is not used |
| 4 | the cap must be proved by stopping, not by conditioning on "never excluded" | R §5 T3′, *Proof route* |
| 4 | zero charge for the reference plan needs a Bellman identity and a history carrying the whole controlled continuation | R §5 T3′: the potential is superharmonic under the reference policy and $h$ carries everything the continuation needs |
| 4 | a finite class does not make the gate computable | R §5 T3′, cost (4) |
| 4 | the strongest useful form: confidence sets and certified safety potentials; the relative threshold | R §5 T3′ |
| 4 | blocking ends only on evidence produced by the policy followed; models that differ only on untried acts keep blocking; infinitely many models | R §5 T3′, cost (3) |
| 4 | full models are not uniquely required; a form over his own traders is not presently justified | R §5 T3′, costs (1) and (5); T4 |
| 4 | the gate changes the feasible set of (B2) and conclusion 3 | R §5 T3′, cost (2) |
| 5 | zero charge is for executing the declared reference policy, not for any plan that publishes | R §3 (b), last item; R §5, *The publication statements* |
| 5 | the reference plan is a declared template with the day's market outputs as inputs | R §1 *Plans*, *The reference plan* |
| 5 | P1 is $2(q-p)(Z-p)$ and needs four availability conditions; it gives usefulness when his error tends to zero | R §5 P1; the identity is checked in `run.py` |
| 5 | P3 does not follow from the inclusion of classes; P4's margin needs further assumptions | R §5 P3, P4; R §6 step 5 |
| 6 | the sources of each guarantee; logical induction gives no transient guarantee; forecast restraint is not small actual worsening | R §3 (b) *Adopted*; R §5 T3′ |
| 6 | the capability claim, and what it does not imply | R §4 obstacle 5 |
| 6 | environmental assumptions (bounded delay, bounded score, no overlap, reliable recording, no effect of the label) follow from no market criterion | R §5 T1 (i) to (vi), each a condition on the record |
| 6 | N3a sound; N3b to be stated as no general guarantee; N3c | R §5 T3′, *Necessity* |
| 7 | P2 reversed the direction (L2) and (L3) supply; two-sided calibration is needed | R §5 P2 |
| 7 | T2's exact charge needs two-sided calibration; pseudorandomness is in the regime before she reads | R §5 T2 |
| 7 | clamping the reference estimate does not preserve calibration; the range is $[-\delta,1]$ | R §2 row (B3); R §1 *The score* |
| 7 | $\lambda>1$ against $\lambda>1+\delta$; $N_{\max}$ finite | R §5 T1; R §1 *The score* |
| 7 | the deferral is misstated: a loss at lag $s$ settles by $d_{k+s+\Delta}$; the publication timeline needs days | R §1 *Time* |
| 7 | "the floor never binds" is unjustified | withdrawn: R §1 *Conditional forecasts*; R §3 (c) |
| 7 | the exploration cost needs a convention | R §3 (c) |
| 7 | unconstrained forecasts still enter admissibility and choice; conclusion 3 is against his own estimates | R §3 (b), first item |
| 7 | the aggregate conclusion permits cancellation across episodes | R §3 (b) *Adopted* |
| 7 | a finite window protects listed lags only; a type not read has loss $0$ | R §1 *The look-ahead window*, *Her protected judgments* |
| 7 | $J$ finite, or summable weights | R §1 *Her protected judgments*: finite |
| 7 | the scope of the main result | R §5 T1, closing paragraph; R head |
