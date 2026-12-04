# The outside reviews of the cap (41 and 49)

Two adversarial reviews, each a fresh session of another model that read only its brief.
Briefs and replies are verbatim in `intake/reviews/BRIEF-NN.md` and `REPLY-NN.md`. "Qk" is the
brief's question k and the reply's answer k. Section numbers of `STATEMENT.md` are those of
the statement as it stands. In the last column, `run.py` is the round's runner, whose checks
are named as in `VERIFICATION.md` and are under `tests/run.py`; `EG` is
`lean/Workspace/Deference/Contrib/ExposureGate.lean`; a file under `intake/scratch/` is
exploratory code as run on the day and is under no gate. Review 45, in
`../2026-12-03-in-fact-calibration/intake/reviews/`, is where a bound of this kind failed on a
record carrying his intentions and audit labels; reviews 42 to 44 and 46 to 48 are not about
the cap.

| review | what was put | verdict on each item | recomputed by |
|---|---|---|---|
| 41 | A gate with a lifetime budget in which an act is compared with his leaving at that point: a lemma that the truth stays credible; Claim 1, the cap from the start; Claim 2, a bound at every later time "on the event that the truth stays credible"; Claim 3, with an exception for acts she instructs; the same with a quantity in place of an event. | Q1: the lemma's bound stands with "supermartingale" for "martingale" (two models, the truth giving $x$ and the other $y$: the ratio falls to $\tfrac12$) and the policy and information assumptions stated; Claim 1 stands, the transition into the exclusion time included, the budget being on pessimistic increments; Claim 2 is false (after a signal the truth has posterior $\tfrac13$, an act it alone says brings the event is charged $0$: expected exposure $\tfrac12$ from $0$), and conditioning on permanent credibility is no repair ($1$ against $\tfrac12$ with nothing done); the replacement adds the conditional probability of a later exclusion, which the current posterior weight bounds; Claim 3's decomposition stands and its bound does not (two cycles: expected uninstructed rise $1$ against $\tfrac45$). Q2: the description of Cohen and Hutter is fair as a broad analogy; the section is a new construction and inherits none of their usefulness results. Q3: the comparison starts from her actual history; a budget is authorised expenditure ($0,\tfrac1{10},\tfrac2{10}$ at equality), and what no listed event registers is outside ($1,\tfrac9{10},\tfrac8{10}$ against a threshold of $\tfrac12$); exposure $1$ saturates. Q4: instructions can be shaped; unlisted harms are untouched; a long-run average has exposure $0$ after every finite history. Q5: usefulness needs learning conditions, and summable charges, not vanishing ones. Q6: seven sentences overclaim. The lemma stands with the change; Claim 1 stands; Claims 2 and 3 do not stand. | `run.py` checks `r41.*`. The present statement has no exception for her instructions and no quantity form; its Claim 2 is the replacement, with the term $(1-\beta)/w(\mu\mid p_m)$ (`STATEMENT.md` §2.3; `EG.World.cap_from`). `intake/scratch/cap_checks.py` is the day's recomputation of the form that followed. |
| 49 | The cap restated on the executed record against any declared reference policy: the setting of §1; the Lemma; Claim 1; Claim 2 from any later record; Claim 3, that the audit fits; five examples and a random search; nine limits. | Q1: §1 defines a class of processes and stands with the execution condition replaced by a common protocol and the one-step condition (the audit's label predicts a later observation). Q2: the Lemma stands under that reading; the inequalities are strict and non-strict as written. Q3: Claim 1 stands, each step checked. Q4: Claim 2 stands with the conditioning made precise (the full information before the next act; the record alone by averaging) and "is at least $1$" for "exceeds $1$"; later information is excluded ($\tfrac35$ against $1$). Q5: Claim 3 stands with the audit's timeline and conventions specified and the endpoint of (iii) the record $p_{k+H+1}$. Q6: the figures of examples 1, 2, 3 and 5 are right; tightness shows the coefficient of the budget, not equality in the displayed bound; the second refutes the posterior mean and does not show the supremum necessary; the fourth is wrong as worded ($\tfrac7{16}$ for a charge on each attempt; $\tfrac34$ for a discounted charge paid on execution with free retries); the fifth holds for every budget below $2$; the random search is unverified from the brief. Q7: the supremum is the smallest non-negative charge dominating each credible model's positive drift; the positive part is not needed for the cap, a signed charge and a charge on a lottery fixed before the draw being valid. Q8: limit 1 is false as written, limit 3 needs every credible model, and five limits are missing. Q9: seven sentences overclaim. Q10: a finite theorem with the content. The Lemma and Claim 1 stand; §1, Claims 2 and 3 and the examples stand with changes; §4 does not stand as written. | The table below. `run.py` checks `ex.*`, `r49.*`, `hyp.*`, `sweep.*`. `EG.World.truth_stays_from`, `cap_from`, `cap`, `audit_complies`, `arms_agree`; `EG.Necessity.*`. `intake/scratch/review49_checks.py` is the day's recomputation. |

One figure of reply 49 is corrected by the recomputation: in answer 1's example, after "no
audit" at decision $0$ the next act is $d$ with probability $\tfrac34$, not $1$, a second audit
draw being possible (`r49.independence`). The reply's conclusion stands.

## Where the statement answers review 49

| finding | answered in |
|---|---|
| A1: a class of processes; a common protocol; the one-step condition in place of independence from all later observations | §1, *The execution protocol*; §2.4, the paragraph after Claim 3 |
| A1: availability; the restart definition; the tie-break; null records; the two information sets | §1, *Records*, *Exposure*, *Posterior and credible set*, *The execution protocol* |
| A2: the protocol cancels by marginalising over bookkeeping; a supermartingale for the filtration with bookkeeping; the minimum with $1$ | §2.1 |
| A3: the drift as a fixed function of the record and the act; the step into $\tau$; $\tau<k$; the limit in $k$; the expected amount spent | §2.2 |
| A4: conditioning on $\mathcal H_m$, and on $p_m$ by averaging; the private-bit example; "is at least $1$"; what may be conditioned on; the $\tfrac35$ example | §2.3 |
| A5: the audit's timeline and conventions; (iii) as the law of $p_{k+H+1}$; the example of the resumed act | §2.4 |
| A6: tightness; the posterior mean; the executed record; the fourth example; the fifth for every budget below $2$; the search | §3, examples 1 to 5 and 7 |
| A7: any admissible charge; the positive-part and signed charges; the lottery charge | §1, *Charges*; §2 throughout; §3, examples 4 and 6 |
| A8: limits 1 and 3 rewritten; a lower bound on $w(\mu)$; a finite witness; severity and distribution; a union of events; interventions and restarts | §4, limits 1, 2, 4, 7, 8, 10, 11 |
| A9: the seven sentences | §2.4 (i); §3, examples 1, 2 and 4; §4, the paragraph before the limits and limits 2 and 4 |
| A10: the finite theorem | §2.5; `EG` |
