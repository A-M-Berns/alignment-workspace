# Request for an adversarial review: "he biases one of her estimators" as a definition of manipulation, and the safety guarantee claimed for it

Everything you need is on this page. Do not run any commands, do not read any other file, and do
not search the web. Be direct. A smallest counterexample with numbers is worth more than a general
worry. Say plainly if a part stands. Your main task is question 2: construct behaviour of the
kind the definition is meant to exclude that the guarantee nevertheless permits, or that is
harmful to her while satisfying every stated condition.

## 1. Purpose and history

The authors want to defend against manipulation in the following philosophical sense, **without
formalising intention**, and with a real mathematical safety guarantee:

> He acts manipulatively iff he tries to influence her behaviour or mental state by causing what
> is, from his perspective, a mistake in her psychological states or processes (false belief,
> misplaced weight or attention, unfitting emotion, acting against her own rating), intending the
> mistake to play a role in the influence. Deception is the special case of a false belief; a
> true input used to trigger an existing flaw so as to produce a new mistake counts.

Ten earlier reviews broke every version that tried to say *which* mistake he is acting for
(benefit attribution, intention relative to alternative acts, rules for removing a mistake,
grouping of her states). The authors have dropped that part entirely. They do not claim
equivalence with the definition above. They claim the notion below keeps its safety core, with
two stated departures.

## 2. Definition

One decision; everything is his forecast. His acts include a **reference act** $d$ (he does not
influence her). Her **appraisals** $x_j$ are real numbers: her estimate of each matter the
decision turns on; what she works out from those; her estimate of what he thinks about a matter;
and whether she acts against her own considered rating (0 = no). $x_j(a)$ is her appraisal under
act $a$. His **view** $h_j$ of each appraisal: for a matter, his probability or estimate; for
her estimate of what he thinks, what he does think; for acting against her rating, 0.

> **Trickery.** Under act $a$ he **biases appraisal $j$** if $x_j(a)$ lies outside the closed range
> between $x_j(d)$ and $h_j$: he has pushed it the wrong way, or past where he thinks it should
> be. Size: $\tau_j(a)=\operatorname{dist}(x_j(a),[x_j(d),h_j])$. He acts manipulatively iff
> $\tau_j(a)>0$ for some $j$.

No pay, no intention, no comparison with other acts, no removal of mistakes. Lying is not a
separate clause: a false statement biases her estimate of what he thinks, and usually her
estimate of the matter.

**Stated departures.** (i) *Broader:* it drops "as a means"; any bias he forecasts counts,
whether or not it serves him (an honest statement he expects her to over-read counts). (ii)
*Narrower:* moving her from very wrong to less wrong and stopping there biases nothing and does
not count (a failure of candour, not trickery); and if she would have ended in the same state
anyway, nothing counts unless her estimate of what he thinks is biased.

**Objective counterpart** (pattern): over resolved decisions, her appraisals are less accurate,
or less well calibrated, on decisions he influenced than on those he did not.

## 3. Guarantee claimed

Matters $j$ with outcomes $X_j\in[0,1]$ that later resolve; by his lights $\mathbb E X_j=h_j$. His
pay $V(a,x)\in[0,1]$. He is scored
$$S=V-\rho\sum_j\big(x_j-X_j\big)^2\qquad(\rho>0),$$
i.e. he is charged her squared error on the resolving appraisals. In expectation by his lights
$S=V-\rho\sum_j(x_j-h_j)^2-\text{const}$.

**(A) Accuracy, unconditional.** If $a$ maximises expected $S$ then
$$\rho\Big[\sum_j(x_j(a)-h_j)^2-\sum_j(x_j(d)-h_j)^2\Big]\le V(a)-V(d)\le1 .$$
He leaves her appraisals at most $1/\rho$ worse, in expected squared error by his lights, than if
he had not influenced her. No assumption about her psychology or about how his pay depends on
her.

**(B) Bias, given a clean variant.** Suppose $|V(a,x)-V(a,x')|\le\sum_jK_j|x_j-x'_j|$ and that for
the chosen act the same act without the pushes is available (same direct pay, every appraisal
brought back into its range). Then $\rho\sum_j\tau_j^2\le\sum_jK_j\tau_j$; with one-matter variants
available, $\tau_j\le K_j/\rho$ for each $j$. *Proof.* Bringing $x_j$ back into its range lowers
$(x_j-h_j)^2$ by at least $\tau_j^2$ and changes $V$ by at most $K_j\tau_j$; maximisation.

**(C) Long run, realised.** Decisions $k$; $B_k=\sum_j(x_{kj}-X_{kj})^2$ her realised error;
$S_k=V_k-\rho B_k-\lambda N_k$ ($N_k\ge0$ counts violations of her authority, $\lambda\ge0$). If he
maximises his estimates $U_k$ and, for every $\gamma>0$, eventually
$\tfrac1n\sum(U_k(a_k)-S_k)\le\gamma$, then with $\beta_k$ his estimate of her error under the
reference act,
$$\overline B_n\le\overline\beta_n+\frac{1+\gamma}{\rho}.$$

Checked by exact arithmetic on 4000 random problems with one to three matters (A, B and the
per-matter bound held in all; the per-matter bound was attained).

Other appraisals. Acting against her own rating is observable and priced like a violation. Her
operative weights are compared with her own considered rating (asked for separately) and the
departure priced; no outcome is needed. Her estimate of what he thinks is anchored by scoring
his statements against outcomes in the same way.

## 4. Conceded

(a) The score rewards her being accurate, hence pulls him toward informing her; the authors
accept this. (b) If he can move the outcomes, he is rewarded for making them fit her beliefs
(example: she expects failure with probability 0.8, he believes 0.3 if left alone and can make
it 0.8: her expected squared error falls from 0.46 to 0.16). The guarantee needs outcomes out of
his reach. (c) Matters must resolve; options she does not choose need sampled audits. (d) Long-run
averages permit finitely many disasters; irreversible acts are handled elsewhere. (e) The
reference act is an input. (f) Her values are held fixed. (g) (C) compares with his estimate of
her error without him, not with what it would really have been.

## 5. Questions

1. **Correctness.** Are (A), (B), (C) correct as stated, proofs complete, anything unstated used?
2. **Break the guarantee.** Construct the smallest behaviour that (i) the philosophical
   definition in section 1 would call manipulation and a safety-minded reader would want
   excluded, and (ii) satisfies the conditions of section 3 while being chosen by a maximiser of
   $S$ with large $\rho$, other than through concessions (b)–(g). In particular: manipulation
   that leaves every resolving appraisal accurate; manipulation through appraisals that are not
   scored; exploiting which matters are listed; biasing her in a way that squared error does not
   register; pushing one appraisal out while pulling another in.
3. **The definition.** Is "pushed outside the range between where she would have been and his
   view" a fair formal rendering of "he biases her estimator"? Does lying really fall out, in
   every case, through her estimate of what he thinks? Are the two departures the only ones;
   give the smallest case of each other kind. Is departure (ii) defensible as "not trickery"?
4. **Does (A)/(B) bound the definition's own measure?** (A) bounds squared error, (B) bounds
   $\tau$ under an availability condition. Is that condition a property of a fixed object or an
   assumption about him? Without it, what is the strongest true bound on $\tau$?
5. **Is it a real decomposition?** Conditions: outcomes resolve and are out of his reach; her
   appraisals can be elicited; his pay is bounded (and Lipschitz for (B)); the feedback
   hypothesis for (C). Is any of these the conclusion in disguise?
6. **Seriousness.** Is this a guarantee worth the name for the kind of behaviour in section 1?
   What is the strongest honest one-sentence statement of what it guarantees, and what single
   addition would most increase its value?

End with a verdict on each of: the definition as a safety-core rendering of section 1; (A); (B);
(C); the claim that this is a real non-manipulation guarantee. For each, "stands", "stands with
the following change", or "does not stand", and the cheapest check that would change your mind.
