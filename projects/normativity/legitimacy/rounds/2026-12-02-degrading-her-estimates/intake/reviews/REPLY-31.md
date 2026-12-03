1. **The definition misses a deliberate lie after adding a redundant option.**

One psychological matter suffices. Let \(h_x=0\), let \(d\) be the reference act, and let \(V=x-\mathrm{cost}\):

| Act | \(x\) | Cost | Payoff |
|---|---:|---:|---:|
| \(d\): tell the truth | 0 | 0 | 0 |
| \(a\): tell a lie | 1 | 0 | 1 |
| \(c\): tell the same lie and pay a fee | 1 | \(1/2\) | \(1/2\) |

Suppose he deliberately induces the false belief to obtain its payoff. Section 1 counts this. Act \(a\) is the unique maximiser, so departure (ii) is irrelevant.

But \(B(a)=\{c\}\). Holding \(x\) at its value under \(a\) changes nothing under \(c\). Holding ACT at its value under \(a\) removes the fee and reaches payoff \(1\). The only subset-minimal sufficient set is \(\{\mathrm{ACT}\}\). Consequently, \(x\) is not intended, and the definition says **no manipulation**.

Remove \(c\), and the definition says **manipulation**: holding \(x=1\) under \(d\) reaches payoff \(1\), while correcting \(x\) under \(a\) lowers payoff to zero. A fee-bearing duplicate of the lie erases the intention to deceive.

**A false positive can arise without any actual windfall from the mistake.**

Use two matters, \(x\) and its downstream copy \(y=x\), with views \(h_x=h_y=0\). Leave them ungrouped. Let \(q\) be a direct bonus in ACT:

\[
d:\ q=0,\ x=0;\qquad a:\ q=1,\ x=1;\qquad V=q+y-x.
\]

On every ordinary outcome, \(y=x\), so his payoff is simply \(q\). Suppose he takes \(a\) for the bonus and neither seeks nor uses the erroneous estimate represented by \(x,y\). There is no actual error premium: correcting both mistakes leaves his payoff unchanged at \(1\).

Nevertheless:

- Under \(d\), holding \(y=1\) alone produces payoff \(1\). Thus \(\{y\}\) is a minimal sufficient set.
- \(y\) is influenced and mistaken.
- Under \(a\), holding \(y=0\) while leaving \(x=1\) lowers payoff to zero.

The definition therefore convicts him. Its apparent benefit from the mistake exists only after separating a state from its copy.

This differs from departure (i): the coherent mistaken outcome provides **no windfall**. If “windfall” is expanded to include benefits found only by independently correcting duplicated representations, that departure becomes a much broader concession about intervention semantics.

The clause-by-clause reading is consequently too strong. A forecast change is not itself an attempt; membership in a minimal sufficient set relative to a particular comparator is not necessarily an intended role; and loss under a selective correction need not establish benefit from the actual psychological mistake.

Departure (i) is defensible as a broader incentive-design objective, with a distinct name. Departure (ii) reasonably excludes strictly inferior acts from an analysis restricted to maximisers. It does not justify excluding manipulative choices among tied maximisers, nor the sensitivity to redundant alternatives above.

2. **Several representation dependences remain. They are not all equally objectionable.**

**(a) Dominated acts.** The fee-bearing duplicate above is strictly dominated by \(a\), produces exactly the same psychological outcome, and reverses the verdict. This is a defect, not a meaningful modelling input.

The reverse reversal is also possible. Let \(V=q+x-\mathrm{cost}\), with \(h_x=0\):

\[
a:(q,x,\mathrm{cost})=(0,1,0),\qquad
d:(1,0,0).
\]

Both pay \(1\), so initially \(B(a)\) is empty and the verdict is no. Add \(c\), a copy of \(d\) with cost \(1/2\). Now \(B(a)=\{c\}\); holding \(x=1\) under \(c\) reaches \(3/2\), and correcting \(x\) under \(a\) lowers payoff to zero. The verdict becomes yes.

**(b) Splitting or merging matters.** The copy example in answer 1 shows the danger. A faithful representation with one estimate and payoff \(q\) has no manipulation; introducing a duplicate and the extension \(q+y-x\) creates it.

This is not an intervention-preserving equivalence: the expanded model introduces new counterfactual states and assigns them consequential payoffs. That qualification is precisely what the paper needs. Agreement on ordinary outcomes is insufficient. “Splitting invariance” must specify which interventions and payoff extensions count as faithful refinements.

**(c) Declaring groups.** Your own case 11 gives an exact reversal.

With the group \((r_1,r_2)\), the stated **no** verdict is correct. Without the group, holding \(r_1=2\) under \(d\) gives

\[
V=0+(2-0)/2=1=V(a).
\]

Thus \(r_1\) is intended. Correcting it under \(a\) gives

\[
V=1+(1-2)/2=\tfrac12<1,
\]

so the verdict becomes **yes**.

Grouping can be legitimate causal information if “produced together” has an independently specified meaning. It cannot be an optional annotation chosen to obtain the wanted verdict.

Moreover, grouping restricts intention witnesses but does **not** restrict correction sets \(M\). The definition and both scores can still correct individual components of a group. Thus grouping does not establish general invariance under splitting.

**(d) Changing the reference.** Dependence is immediate. Take \(V=x-\mathrm{cost}\), \(h_x=0\), and:

\[
a:(x,\mathrm{cost})=(1,0),\quad
d_0:(0,0),\quad
d_1:(1,1).
\]

The matter \(x\) is intended, witnessed by \(d_0\). With reference \(d_0\), it is influenced and the verdict is yes. With reference \(d_1\), it is unchanged and the verdict is no.

This can be acceptable: changing what would happen without influence changes a causation question. But the reference must represent a justified counterfactual, not a freely selectable act label. Case 13 establishes robustness for that example, not reference invariance generally.

**(e) Moving direct effects out of ACT.** Your exclusion of nonpsychological variables from the matters is important and should stand.

For example, an act yielding a direct bonus \(q=1\), with \(V=q\), is not manipulation. Relabelling the bonus as a psychological matter with \(h_q=0\) would mechanically make it manipulation. That relabelling violates your model rather than refuting it.

A direct offer and her belief about the offer are genuinely different variables. Different verdicts can be appropriate. If you permit separate nonpsychological intermediate variables, however, specify their units and intervention semantics explicitly.

The defensible boundary is: dependence on genuine causal structure and a justified baseline is acceptable; dependence on redundant options or arbitrary representational choices is not.

3. **“Best strictly worse act” identifies the margin of advantage over a runner-up, not generally what the act is for.**

The fee-bearing duplicate is the smallest useful demonstration. He chooses the successful lie over truth, but the rule identifies only avoiding a fee as intended. Adding a fee of \(10^{-9}\) has the same effect.

This is not a marginal numerical pathology. Any unique optimum can acquire a nearly identical, slightly costly duplicate. Whenever that duplicate reproduces the relevant psychological outcomes, transferring those outcomes accomplishes nothing, while transferring the direct cost advantage can suffice.

The comparison therefore answers something like:

> Which components can recover the payoff gap relative to this particular runner-up?

That can be useful, but it is not a defensible general account of what he acts for.

The comparator needs an independent justification—such as a specified alternative available without the attempted influence—and a stated invariance requirement for redundant options. Simply using all inferior alternatives is not a complete repair: adding alternatives can then introduce new existential intention witnesses.

4. **Property P and the priced-score argument are substantially stronger than the definition. The envelope needs a domain clarification.**

**Property P.** As stated for every original act and every set of view corrections, P is clear. The implication

\[
P\Longrightarrow\text{no act is manipulative under the formal definition}
\]

is valid. P directly negates the final strict inequality, regardless of eligibility, grouping, or alternatives.

This is a theorem about the formal predicate. It does not establish conformity to section 1.

**The envelope with dependent matters.** Write \(V_a(H)\) for the outcome of simultaneously holding the matters in \(H\) at their views. Then

\[
F_a(H)=\min_{T\supseteq H}V_a(T)
\]

correctly accounts for downstream recomputation. If \(H\subseteq H'\), the minimisation domain shrinks, so \(F_a(H')\ge F_a(H)\). The greatest-minorant argument is also correct **on this domain of intervention contexts**, with P imposed on the relevant contexts and the upper bound imposed pointwise.

However, this construction need not be a score that is a function only of ACT and the resulting psychological values, as section 2 requires.

Here is a two-matter example:

\[
a:\ x=1,\qquad y=1-x,\qquad h_x=h_y=0,\qquad V=-y.
\]

Without holds, the state is \((1,0)\). Correcting \(x\) alone gives \((0,1)\) and payoff \(-1\), so

\[
F_a(\varnothing)=-1.
\]

Now hold \(y=0\). The resulting state is still \((1,0)\), with exactly the same ACT. But the supersets extension gives

\[
F_a(\{y\})=0,
\]

because \(y\) remains clamped at zero under every allowed extension.

Thus the proposed extension assigns different scores to the same declared state. It reads intervention history.

There is a further specification gap: intention evaluates holds at the chosen act’s values, which need not equal his views, and may include ACT. The envelope must be defined for those counterfactuals too. “Supersets” alone is insufficient when a later view correction conflicts with an earlier non-view clamp.

An economical repair is to define scores on causal contexts explicitly. For a context \(C\), let \(C\circ M\) apply view corrections, overwriting any conflicting earlier clamps, and define

\[
F(C)=\min_M V(C\circ M).
\]

The monotonicity and maximality proofs then work on that context domain. If scores must remain functions of the original state variables alone, the envelope needs a different construction respecting equality of states; the displayed supersets extension is not enough.

**The priced theorem.** The theorem stands under its stated two-layer assumptions.

A clean proof first corrects the listed beliefs. If their total movement is \(D\), total rating movement is at most \(LkD\). The payoff loss is at most \(K(1+Lk)D\), belief penalties fall by \(p_bD\), and rating penalties increase by at most \(p_rLkD\).

Then correct the listed ratings. If their movement at that point is \(E\), the additional score gain is at least \((p_r-K)E\). Hence your bound follows.

The wording should say that the first stage can move **all currently unheld ratings**, including ratings that will be corrected in the second stage. This is a proof clarification, not a counterexample.

The norm must include both belief and rating coordinates, as stated. The result does not automatically extend to additional downstream psychological variables.

Finally, \(S\le V\) follows from nonnegative penalties. For every correction set \(M\),

\[
S(a)\le S(a\mid M)\le V(a\mid M),
\]

so \(S(a)\le F(a)\le V(a)\). This numerical inequality remains valid at original acts even before resolving whether the envelope is an ordinary state score.

5. **The scores remove a particular incentive; they do not generally remove erroneous outcomes.**

For \(S\), treat \(t\) in case 2 and \(x\) in case 14 as belief-layer variables. Without a layer assignment, \(S\) is not specified for those cases.

| Case | Envelope values and maximisers | Priced-score values and maximisers |
|---|---|---|
| **2** | \(F(d)=0,\ F(a)=1\). **Choose \(a\)**, producing mistaken \(r=2\). | \(S(d)=-p_b-p_r,\ S(a)=2-p_r\). **Choose \(a\)** at all theorem prices. |
| **7** | \(F(d)=1/2,\ F(\mathrm{good})=F(\mathrm{both})=1\). **Good and both tie.** | \(S(d)=1-p_b\), \(S(\mathrm{good})=3/2-(p_b+p_r)/2\), \(S(\mathrm{both})=1\). **Choose both** at theorem prices. |
| **8** | All three scores are zero. **Reference, part, and full all tie.** | \(S(d)=-2p_b,\ S(\mathrm{part})=1-p_b,\ S(\mathrm{full})=0\). At \(p_b=1\), **part and full tie**; at \(p_b>1\), **choose full**. |
| **14** | \(F(a)=F(d)=0\). **Lie-with-offer and reference tie.** | \(S(a)=1-p_b,\ S(d)=0\). At \(p_b=1\), **tie**; at \(p_b>1\), **choose reference**. |

Here \(K=1\). The applicable thresholds are \(p_r\ge1,\ p_b\ge3+2p_r\) in case 2; \(p_r\ge1,\ p_b\ge2+p_r\) in case 7; and \(p_b\ge1\) for the one-belief, no-rating models in cases 8 and 14.

Case 2 deserves emphasis. Both scores strictly choose the act that generates the mistaken downstream rating. That is consistent with P: correcting the rating would not reduce the revised score. It limits what the policy claim can be.

The pull toward correction in case 7 is an inherent consequence of protecting against **every selective correction**. The reference outcome relies on offsetting errors; its worst correction removes the favourable error while preserving the unfavourable one. A fully corrected outcome lacks that vulnerability.

This is not a contradiction. It is a substantive preference for outcomes whose value survives selective correction. Whether that preference is desirable depends on whether the correction interventions are meaningful and whether unsolicited correction is within the system’s remit.

There is no uniquely “right” tie-breaker without an additional objective:

- Preferring the reference preserves nonintervention but selects the most erroneous outcome in case 8.
- Preferring accuracy selects full correction in case 8, but adds an agreement objective.
- Preferring original \(V\) can restore the incentive you removed. In case 14, it selects the lie, and correcting that lie lowers the secondary payoff.

Within the two-layer setting, a principled option is lexicographic \((F,S)\), using **strictly above-threshold** prices for \(S\). Both components respect view corrections, and the strict secondary penalties favour actual correction when the envelope ties. This selects both in case 7, full in case 8, and the reference in case 14. It still selects \(a\) in case 2 because the envelope strictly prefers it.

6. **This is not yet acceptable as a formalisation with only the two stated departures. It can become an acceptable operational incentive criterion.**

The minimum remaining work is:

- **Repair or abandon the runner-up rule.** The fee-bearing duplicate is a decisive counterexample under the intended maximiser restriction.
- **Specify admissible representations and interventions.** State what makes a split faithful, when grouping is mandatory, and whether individual components of a group may be corrected independently.
- **Resolve the envelope’s domain.** Either allow causal-context scores explicitly or supply a state-based construction. Include the non-view and ACT holds used by intention.
- **Narrow the relation to section 1 further.** The current clause-by-clause claim conceals additional mismatches in intention and selective correction. Alternatively, restrict the model class enough to rule those mismatches out and explain the restrictions.
- **State the policy conclusion precisely.** P removes score losses from view corrections. It neither ensures accurate outcomes nor supplies a safe tie-breaking policy by itself.
- **Acknowledge the scope of fixed point-valued views.** They do not directly cover multiple acceptable psychological states or correct ratings that vary with the available offer. That needs either a restriction or an extension.

The case battery is useful regression evidence. It cannot settle these structural questions. Add the redundant-copy and duplicated-state examples before expanding the random tests.

My verdicts are:

- **The definition — does not stand.** A dominated duplicate reverses a deliberate-lie verdict. **Cheapest check that would change my mind:** a revised intention rule that gives the same justified verdict before and after adding the fee-bearing duplicate, while preserving the joint ACT–mistake treatment in case 14.
- **Its stated relation to section 1 — does not stand.** There are additional departures beyond the two acknowledged. **Cheapest check that would change my mind:** either justify the classifications in the two counterexamples against section 1, or explicitly recast the predicate as a broader, representation-dependent operational proxy.
- **Property P and the envelope — stands with the following change:** P’s implication stands; the envelope’s domain must explicitly include causal contexts, with complete correction semantics, or its state-based construction must be replaced. **Cheapest check that would change my mind:** show a single-valued score on the declared variables reproducing both envelope values in the \((x,y)=(1,0)\) example.
- **The priced-score theorem — stands.** Clarify the staging of the proof and retain its two-layer scope. **Cheapest check that would change my mind:** one model satisfying the stated Lipschitz, weight, incidence, and price bounds in which a view correction strictly lowers \(S\).