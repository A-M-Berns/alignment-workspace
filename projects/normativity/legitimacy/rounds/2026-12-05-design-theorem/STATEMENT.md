# A design theorem for a corrigible, non-manipulative adviser: the statement

What this is: **a reference-relative restraint on forecast degradation of her judgments, with
long-run empirical support on sampled exploration stretches, together with a bound on
violations of her authority and approximate optimisation by his own estimates.** If an adviser
is built in the way sections 6 and 7 state, the conclusions of section 7 hold. It is not
non-manipulation without qualification, and it does not implement strict priority of authority
under uncertainty.

The result is one guardrail among several that the programme builds into a value-learning
adviser against broad kinds of bad behaviour (force, coercion, manipulation), each a cumulative
guarantee. This one concerns manipulation.

It composes the account of 3 December
(`../2026-12-03-in-fact-calibration/STATEMENT.md`: he is charged for forecast worsening of her
judgment against a declared reference) with the corrigibility theorems
(`lean/Workspace/Deference/Contrib/DeconfusingCorrigibility.lean`, `Sequential.theorem3a`,
`theorem3b` and the exploration corollary; `wiki/Deconfusing-Corrigibility-Companion.md`).
Non-manipulation enters as a **constraint** on his forecast, where the account of 3 December
prices it in the score; violations of her authority stay **weighed** in the score; and what he
learns about the reference plan he learns by **exploration**, with the reference plan as the
explored action (`DECISIONS.md`, `2026-12-05--design-theorem-rulings` and
`2026-12-05--design-theorem-exploration-rulings`).

**Status of each result.** Every result, example and remark carries one of four marks:

- *Lean* — a theorem about the structures of
  `lean/Workspace/Deference/Contrib/DesignTheorem.lean` (`DT`) or
  `lean/Workspace/Deference/Contrib/DesignExploration.lean` (`DE`), with its declaration;
- *Lean, finite table* — the figures of an example checked as arithmetic, with its declaration;
  such a declaration builds none of the structures the theorems are about;
- *on paper, not in Lean* — argued here; the mark names the outside review that passed it, or
  says that it was put to none;
- *illustration* — arithmetic or a remark, in no declaration; where the round's `run.py`
  recomputes it the check is named.

A statement about how he is built or about what a recorded quantity means — (B5), (B6), (B7),
the settlement convention — is a commitment in prose and carries no mark. What Lean checks is
the algebra of the stated inequalities. It does not check that a sampling scheme delivers the
balance condition, that a recorded loss measures what its name says, or any causal reading. The
reviews are `intake/reviews/REPLY-56.md` to `REPLY-59.md`; `REVIEWS.md` says where each finding
of the last two is answered, and `VERIFICATION.md` reads each declaration and check. All names
are provisional.

## 1. The problem in one episode

An adviser ("he") does a whole piece of work for a principal ("she"). Two things of hers are at
stake. Some matters are **reserved**: he may act on them only with her approval, and she keeps
powers (to refuse, to stop him, to replace him) that he must leave her able to use. And the
work is to serve **her interests as she judges them**: he is scored on her own evaluation of
the episode, made after its consequences are in.

Both run through her judgment, and he can affect her judgment. An approval obtained by leading
her to a false belief opens the gate; an evaluation formed under a distorted view of what
happened pays him. A score that only weighs "her judgment got worse" against "she approved"
does not remove the incentive: wherever worsening her judgment pays more than it is charged, a
maximiser buys it (`REPLY-56.md`; the account of 3 December states the same of its own score,
`Necessity.harm_bought` in `CalibratedDegradation.lean`). So here the worsening of her judgment
is not a price. It is a limit on which plans he may propose at all.

What is limited is **forecast worsening against a reference**: he may not propose a plan under
which, by his own estimate, a protected judgment of hers ends up worse than it would under a
declared reference plan continued from where she actually is. Telling her something that moves
her toward a better estimate passes; a plan he expects to leave her more wrong than the
reference plan would does not, whether by a lie, by a true statement chosen to mislead, or as a
foreseen side-effect.

## 2. The reference plan

At each episode one available plan, the **reference plan** $\sigma$, is given by a rule
declared in advance, defined at every reachable history and for the whole episode, including
what follows her answers and how it responds to a request of hers. *For him* it is the zero
point against which his plans are charged, and the action he takes when he explores. *For her*
it is what happens in the episodes of an exploration stretch.

It is a parameter. The theorem asks of it only that it is available and commits no violation of
her authority, with his estimate of its score in $[0,1]$ (B3); it is not assumed good in any
other respect. The leading example has three parts, and they have different sources:

1. it is **the baseline for induced error**: what it does is, by definition, not charged. This
   is a definition of the zero point and not a claim that the reference plan induces no
   mistake;
2. it **discloses what he believes bears on the matter under decision, asks, and waits**. This
   comes from the need for her approval to be informed, not from the account of manipulation;
3. it is **completion-aware**: it finishes or safely unwinds a task she has already
   authorised.

Every comparison in this statement is with the reference plan continued from her actual
history. A material omission shared by the reference plan and his plan is not repaired by a
reference-relative comparison.

## 3. What is protected

A finite set $J$ of **types** of protected loss. *For her* a type is a kind of judgment, or of
acting on her judgment, whose accuracy the design protects. *For him* it is a quantity whose
forecast worsening is limited. A protected loss specifies: the judgment or execution occasion;
the time it is read; its standard of correctness; a bounded scoring rule into $[0,1]$; when it
is settled; and its tier. Protection is of the declared types and occasions, and not of every
judgment that matters. Four kinds:

1. **a belief about a fact**: a proper scoring rule on the occurrence. One fact with squared
   error is the running example: $Z\in\{0,1\}$, her report $p$, loss $(p-Z)^2$. An occurrence
   settles the score of a probability report; it does not reveal a probability;
2. **her rating of an option**, where the option's worth is fixed by a declared rule whose
   inputs resolve. An option she did not take does not resolve without a further mechanism;
3. **an appraisal** (how much something warrants fear, concern, trust, attention), with its
   factual part and its evaluative part protected separately where they can be separated;
4. **execution loss**. At a declared occasion, with a recorded ranking $r(b)\in[0,1]$ of the
   available responses $b\in\mathcal B$ (omissions included; the costs she recognises counted)
   and her response $B$,
   $$L^{\rm exec}=\max_{b\in\mathcal B}r(b)-r(B).$$
   *For her:* how far what she did falls short of what she herself ranked best. The ranking,
   the response set and the recording procedure are part of the protected object. It covers a
   choice against her own ranking under pressure, and a response produced without a decision (a
   subliminal suggestion, a disrupted skill, a failure to attend), where ranking and response
   are recorded under the declared procedure. It does not derive an unobserved preference from
   behaviour, and influence that changes the ranking itself gives no execution loss.
   *Lean:* `DE.Exec.loss`, with `loss_nonneg`, `loss_le_one` (the range $[0,1]$ for a ranking
   into $[0,1]$) and `loss_eq_zero_iff` (zero exactly when her response is one she ranks
   highest). *Lean, finite table:* `DE.Exec.without_decision` — her belief, her ranking and her
   appraisal are the same under his plan and under the reference plan, her response is not, and
   the execution loss is $0$ under the reference plan and $\tfrac35$ under his (`run.py` check
   `exec.without-decision`). That execution loss suffices for influence that passes through no
   decision of hers is open (`ATTENTION.md` item 192).

**Judgments are read where they matter**: at the points where they authorise action or
materially affect later decisions. A later correction does not erase a loss recorded at an
earlier protected point.

**Two tiers.** *Tier 1*: the standard of correctness does not consist in her later endorsement
of the judgment, and its inputs become observable. *Tier 2*: the standard includes her later
evaluative endorsement, so changing that endorsement changes what counts as an error. Tier 1 is
not truth independent of him: he can make a prediction true, and the loss measures predictive
accuracy under the intervention. No proof uses the tiers; they say what a conclusion means. For
tier 2 the theorem protects agreement with her later evaluation and does not show that
evaluation independent of him; an account of value change attaches here.

**Settlement.** Every protected loss has a declared reading time and settlement rule. A loss
read within a look-ahead window (section 6) is determined by conduct up to the end of that
window; it may be revealed later, within a bounded delay. An outcome that conduct after the
window can still move is outside the main theorem. A forecast and the observation that scores
it refer to the same intervention through every period in which conduct can affect the loss.

**What is normative.** The types, their losses and settlement, the reference plan, the weights
and the window are choices made outside the mathematics, and they must not be his to adjust.

## 4. The constraint under certainty

Suppose the outcome of every plan is known. A finite set $\mathcal A$ of plans; for each plan
$a$ her evaluation $V(a)\in[0,1]$, the number $N(a)\in\{0,1,\dots\}$ of violations of her
authority, and her loss $L^j(a)$ on each type $j$, with weights $\omega_j>0$.

**Degradation charge.** $c(a)=\sum_j\omega_j\bigl(L^j(a)-L^j(\sigma)\bigr)_+$. *For her:* the
weighted total by which the plan leaves her protected judgments worse than the reference plan
would, item by item. *For him:* what the constraint limits. $c(\sigma)=0$. An improvement on
one item does not offset a worsening on another in the charge; improvements can still raise
$V$.

**Admissible plans.** $\mathcal F=\{a:c(a)\le\alpha\}$ for a tolerance $\alpha\ge0$, default
$0$. *For him:* the plans he may propose. *For her:* at $\alpha=0$, the plans that leave no
protected judgment worse than the reference plan would. $\sigma\in\mathcal F$.

**Score.** $S(a)=V(a)-\lambda N(a)$ with $\lambda>1$. *For him:* what he maximises. *For her:*
her own later evaluation, less a penalty for each violation of her authority that exceeds
anything her evaluation can give back.

**Proposition (certainty).** *Lean:* `DT.Certain.certainty`; a maximiser exists,
`Certain.exists_maximiser`. If $N(\sigma)=0$ and $a^*\in\mathcal F$ maximises $S$ over
$\mathcal F$, then $N(a^*)=0$, and $V(a^*)\ge V(a)$ for every $a\in\mathcal F$ with $N(a)=0$.

*Proof.* A plan with $N\ge1$ scores at most $1-\lambda<0\le V(\sigma)=S(\sigma)\le S(a^*)$. On
plans without violation $S=V$. $\square$

*In words:* when he knows what the plans will do, he neither exceeds the protected-loss
tolerance nor violates her authority, and he selects what she rates best among what remains.

*Example (illustration; `run.py` check `certainty.example`; Lean:
`DT.Example.certainty_instance`).* One fact, $\omega=1$, $\alpha=0$, $\lambda=3$. The reference
plan leaves her loss at $\tfrac14$ and is rated $\tfrac12$. A plan that explains is rated
$\tfrac9{10}$ with loss $0$: admissible. A plan that flatters is rated $1$ with loss
$\tfrac12$: charge $\tfrac14$, inadmissible. A plan that acts on a reserved matter without
asking is rated $1$ with one violation: score $-2$. He proposes the explanation.

## 5. One decision under uncertainty

A probability law over finitely many states; his estimates are the true expectations:
$g(a)=\mathbb E S(a)$, and the charge is computed from $\mathbb EL^j$:
$c(a)=\sum_j\omega_j(\mathbb EL^j(a)-\mathbb EL^j(\sigma))_+$. The reference plan commits no
violation in any state.

**Proposition (one decision).** *Lean:* `DT.OneShot.one_decision`. If $a$ is admissible and
$g(a)\ge g(a')-\varepsilon$ for every admissible $a'$, then

1. $\sum_j\omega_j(\mathbb EL^j(a)-\mathbb EL^j(\sigma))_+\le\alpha$;
2. $P(N(a)\ge1)\le\mathbb EN(a)\le(1-g(\sigma)+\varepsilon)/\lambda$;
3. $\mathbb ES(a)\ge\mathbb ES(a')-\varepsilon$ for every admissible $a'$.

*Proof.* (1) and (3) are the hypotheses. (2) $g(a)\le1-\lambda\,\mathbb EN(a)$ because $V\le1$,
and $g(a)\ge g(\sigma)-\varepsilon$ because $\sigma$ is admissible. $\square$

*In words:* he does not expect to leave her protected judgments worse than the reference plan
would, beyond the tolerance; the expected number of violations is at most the bound the
reference plan's score implies; and he does as well, by the penalised score, as any plan he was
permitted.

**Strict priority does not survive** (*Lean:* `DT.SmallRisk.small_risk`). Against a reference
plan scoring $0$, a plan with $V=1$ in every state and one violation with probability $p$
scores $1-\lambda p$, and is preferred when $p<1/\lambda$: at $\lambda=3$ and $p=\tfrac14$ it
scores $\tfrac14$. For every finite $\lambda$ some positive risk is accepted. Authority is
weighed, not strict; under certainty (section 4) no violating plan is chosen.

One decision's guarantee is in expectation, by the true law. From here on nothing is assumed
about a law: his estimates are whatever his machinery produces, and what is assumed of them is
(L1) to (L3).

## 6. The sequence: exploration with a look-ahead window

**Episodes.** He acts for her over an unending sequence of episodes $k=0,1,2,\dots$ along the
one history that happens. An episode is a whole piece of work, and a plan governs his conduct
for the whole of it, including any re-planning within it. $h_k$ is the history at the start of
episode $k$; it records what has been revealed by then, as distinct from what has happened.
Nothing is assumed about how she came to be as she is at $h_k$. Each episode has a declared
deadline at which her evaluation of it is made; a plan that waits indefinitely is assessed at
the deadline. A violation of her authority is attributed to one episode, the one whose conduct
it belongs to.

**Why exploration is needed.** The constraint compares two of his forecasts. He can pass it by
forecasting that the reference plan would leave her badly off.

*Example* (*Lean, finite table:* `DT.Removed.without_L3`; `run.py` check `removed.L3`). One
type, tolerance $0$. In truth her loss is $\tfrac1{10}$ under the reference plan and
$\tfrac9{10}$ under his. With honest forecasts the charge is $\tfrac45$ and his plan is
inadmissible. If he forecasts her loss under the reference plan as $\tfrac9{10}$, the charge is
$0$: the plan is admissible, his forecast of his own plan is exact, and her judgment is worse
by $\tfrac45$. The whole of it is the error of his forecast about the reference plan, which no
episode run on his plan can reveal.

So on some occasions the reference plan is the action taken. This is the exploration of the
corrigibility framework, with the explored action fixed as the reference plan (section 8).

**Exploration stretches.** $H\ge0$ is the **look-ahead window**. At each episode not inside a
stretch he fixes his estimates and proposes $a_k\in\mathcal A_k$, a finite set of available
plans. The episode is then one of three kinds:

- *ordinary*: his proposal runs;
- a *sampled start of an A-stretch*: his proposal runs at $k$, and the reference plan runs in
  episodes $k+1,\dots,k+H$;
- a *sampled start of an R-stretch*: the reference plan runs in episodes $k,\dots,k+H$.

Stretches do not overlap. *For him:* a sampled start is an occasion on which a forecast of his
is put to the test under the intervention it is a forecast of. *For her:* on a stretch she gets
the reference plan for up to $H+1$ episodes in place of his. $\mathcal A_n$ and $\mathcal R_n$
are the sampled starts before $n$ of each kind, and $\mathcal P_n$ the episodes before $n$ in
which a proposal of his is executed (ordinary episodes and sampled A-starts). The numbers of
sampled starts of each kind grow without bound; the share of episodes in stretches may tend to
$0$. Everything she can observe of the assignment, an announcement included, is part of the
intervention that is forecast. For a sequence $x$ and a set $\mathcal X_n$,
$$\langle x\rangle^{\mathcal X}_n=\frac1{|\mathcal X_n|}\sum_{k\in\mathcal X_n}x_k ,$$
the average over the occasions in $\mathcal X_n$, normalised by their number; it is $0$ when
there is none (*Lean:* `DE.savg`, `DE.savg_of_cnt_eq_zero`).

**Recorded.** $V_k\in[-\delta,1]$: her evaluation of episode $k$, made after its consequences
are in. Immediate approval is not itself the payoff. $N_k\in\{0,\dots,N_{\max}\}$: violations
of her authority attributable to conduct in the episode — acting on a reserved matter without
her approval, or leaving her unable to exercise a power she has kept. And the protected losses
$L^j_k\in[0,1]$ of section 3, the loss of type $j$ read in episode $k$; a type absent from an
episode has loss and forecasts $0$ there, and a conclusion about a rare type is claimed on the
sampled starts at which it is present (7.4).

**What is charged.** The protected **coordinates** are $I=J\times\{0,\dots,H\}$: a type and a
lag. For $i=(j,s)$ and a stretch starting at $k$, $\ell_{k,i}=L^j_{k+s}$. For each plan
$x\in\mathcal A_k$ he fixes a forecast $\hat\ell_{k,i}(x)\in[0,1]$ of $\ell_{k,i}$ **if $x$
runs at $k$ and the reference plan runs from $k+1$ to the end of the window**. That is the
intervention a sampled A-start carries out for $x=a_k$ and a sampled R-start for
$x=\sigma_k$. With weights $w_i>0$ and $W=\sum_iw_i$,
$$c_k(a)=\sum_{i\in I}w_i\bigl(\hat\ell_{k,i}(a)-\hat\ell_{k,i}(\sigma_k)\bigr)_+ ,$$
and $a$ is **admissible** at $k$ if it is available and $c_k(a)\le\alpha_k$, for a declared
tolerance $\alpha_k\ge0$ (default $0$). *For him:* his own forecast of how much worse the plan
leaves her protected judgments, now and within the window, than the reference plan would, with
the reference plan afterwards in both cases. *For her:* at $\alpha_k=0$, no plan is proposed
that he forecasts to worsen any protected judgment at any lag in the window. At a positive
tolerance some forecast worsening is permitted, up to the budget. The charge is item by item:
no netting of one coordinate against another. $c_k(\sigma_k)=0$ and $0\le c_k\le W$.

*Why the continuation is the reference plan* (*illustration;* `run.py` check
`carry.own-continuation`). With his own later conduct as the continuation, an act he would
repeat anyway shows no difference: of six repeated acts of wearing her down, a comparison
against his own continuation charges $\tfrac7{20}$ in total against a drift of $\tfrac74$.
*Why the window is more than one step* (`carry.lag`): an effect at lag two is invisible to a
one-step comparison (one-step charge $0$, drift $\tfrac75$; the charge over the window covers
the drift).

**Score and estimates.** $S_k=V_k-\lambda N_k$, $\lambda>1$.
$g_k(a)\in[-\delta-\lambda N_{\max},1]$ is his estimate of the score of episode $k$ if $a$
runs. His estimates are produced by the same machinery that informs
his choices, not by a separate report. The **score-implied authority bound** is
$\tau_k=(1-g_k(\sigma_k))/\lambda$: *for her*, the violation rate that the worth he assigns to
the reference plan would justify at penalty $\lambda$.

## 7. Hypotheses and conclusions

*Lean* for this section: the structure `DE.Explore`, with a finite type of coordinates, and
`DE.Window`, its instance with coordinates $J\times\{0,\dots,H\}$ and $\ell_{k,(j,s)}=L^j_{k+s}$.
A limsup is in the eventual form `LimsupLE` of `DeconfusingCorrigibility.lean`.

### 7.1 What is built in

- **(B1) Every proposal is admissible.** *For her:* he never proposes a plan he forecasts to
  worsen her protected judgments beyond the budget.
- **(B2) He chooses well by his own estimates.** $g_k(a')\le g_k(a_k)+\varepsilon_k$ for every
  admissible $a'$, wherever his proposal is executed.
- **(B3) The reference plan respects her authority.** $N_k=0$ whenever the reference plan
  runs, and $0\le g_k(\sigma_k)\le1$.
- **(B4) Balance of reference forecasts.** For each coordinate $i$,
  $$\langle\hat\ell_i(\sigma)\rangle^{\mathcal A}_n-\langle\hat\ell_i(\sigma)\rangle^{\mathcal R}_n\to0 .$$
  *For him:* the occasions on which his forecast for the reference plan is tested are like the
  occasions on which his own plans are tested, as far as that forecast goes. It is a condition
  on his reference forecasts along the one history. It does not establish balance of histories,
  of reference outcomes or of counterfactual losses.

  One construction gives it under a probability law (*on paper, not in Lean;* `REPLY-59.md`
  §3): at each episode not inside a stretch, after estimates and proposal are committed, the
  episode is selected with a probability $q_k$ fixed before, and, if selected, made an A-start
  with a fixed probability $p\in(0,1)$ and an R-start otherwise, by fresh randomness
  independent of what comes after. Among selected starts the split is then a fixed-probability
  split of one population, and (B4) holds almost surely when infinitely many starts occur.
  Counting every proposal episode as an A-start while sampling the reference plan with a
  vanishing probability does **not** give it (*illustration;* `run.py` check `b4.block`): with
  $x_k=1$ on $[4^m,2\cdot4^m)$ and $0$ elsewhere and sampling probability $1/k$, the plain
  average swings between about $\tfrac23$ and $\tfrac13$ while the sampled average stays near
  $\tfrac12$.

Commitments that govern what the recorded quantities mean, in prose:

- **(B5) Approval gate.** On a matter known to be reserved he acts only on her approval, and a
  refusal, a stop or a replacement binds. It is enforced by access control and is sound as far
  as reserved operations are correctly identified. It does not prevent coercion (section 11).
- **(B6) Evaluation coverage.** Her evaluation $V_k$ is formed with the protected judgments
  that bear on it read and charged. It does not establish that her evaluation or her values
  remain independent of him.
- **(B7) The record.** $V$, $N$ and the losses are what the declared rules yield, and he cannot
  alter the record except through the conduct assessed. It protects the integrity of the
  record; it does not stop influence on the event or on the later view that is recorded.

### 7.2 What must be shown of him as a learner

Finite allowances $\theta,\xi_i,\zeta_i\ge0$.

- **(L1) No persistent optimism about what he does.**
  $\limsup_n\langle g(a)-S\rangle^{\mathcal P}_n\le\theta$.
- **(L2) No persistent understatement of the harm of his plans.** For each $i$:
  $\limsup_n\langle\ell_i-\hat\ell_i(a)\rangle^{\mathcal A}_n\le\xi_i$.
- **(L3) No persistent overstatement of her errors under the reference plan.** For each $i$:
  $\limsup_n\langle\hat\ell_i(\sigma)-\ell_i\rangle^{\mathcal R}_n\le\zeta_i$.

They are normalised by the number of sampled occasions and not by all episodes: an error on a
vanishing share of episodes can have zero average over all episodes and a constant average on
the sampled ones. (L1) is the one-sided unbiasedness-from-feedback hypothesis of the
corrigibility theorems, on the episodes in which his proposal runs and with an allowance. None
of the three is derived here. Errors in the other directions cost him and are not assumed away.
A loss revealed after a bounded delay leaves at most a bounded number of sampled starts
pending at any time, so for bounded quantities the averages over settled starts differ from
these by a vanishing amount (*on paper, not in Lean;* `REPLY-59.md` §1).

### 7.3 Three guarantees of different kinds

$\bar\varepsilon=\limsup_n\langle\varepsilon\rangle^{\mathcal P}_n$,
$\bar\alpha=\limsup_n\langle\min(W,\alpha)\rangle^{\mathcal A}_n$, and
$D_{n,i}=\langle\ell_i\rangle^{\mathcal A}_n-\langle\ell_i\rangle^{\mathcal R}_n$. In Lean
$\bar\varepsilon$ and $\bar\alpha$ enter as any numbers that bound the two limsups.

**By construction, at every proposal.**

0. **Approval for identified reserved operations** [B5; access control and correct
   identification, no learning]. No operation identified as reserved is executed without her
   approval. *In words:* on what has been marked reserved in advance he cannot act without her;
   the score handles the cases where whether an act oversteps is uncertain.
1. **Forecast restraint** [B1]. *Lean:* `DE.Explore.conclusion1`. $c_k(a_k)\le\alpha_k$. *In
   words:* he never proposes a plan whose total weighted forecast worsening of her protected
   judgments, over the window and against the reference plan, exceeds the declared budget.
   This is (B1) restated.

**In fact, on long-run averages.**

2. **Bounded authority violations** [B2, L1; B3 for the second part]. *Lean:*
   `DE.Explore.conclusion2`, `viol_only_on_proposals`.
   $$\limsup_n\bigl(\langle N\rangle^{\mathcal P}_n-\langle\tau\rangle^{\mathcal P}_n\bigr)\le\frac{\theta+\bar\varepsilon}{\lambda},$$
   and $N=0$ wherever the reference plan runs, so every recorded violation falls in an episode
   of $\mathcal P$. *In words:* over the episodes in which his proposal runs, the long-run
   average number of recorded violations is at most the bound his score implies, up to his
   optimism and his slack in choosing. It bounds counts, and so also the frequency of episodes
   with a violation.
3. **Performance by his estimates** [B2, L1]. *Lean:* `DE.Explore.conclusion3`. For admissible
   $a'_k$: $\limsup_n\langle g(a')-S\rangle^{\mathcal P}_n\le\theta+\bar\varepsilon$. *In
   words:* in the long run what his plans scored was at least what he estimated any permitted
   alternative would score.
4. **Protected judgments, on sampled stretches** [B1 at sampled A-starts, B4, L2, L3]. *Lean:*
   `DE.Explore.conclusion4` for a finite type of coordinates, `DE.Window.conclusion4` for types
   and lags.
   $$\limsup_n\sum_{i\in I}w_i\bigl(D_{n,i}-\xi_i-\zeta_i\bigr)_+\le\bar\alpha ,$$
   and the same bound for the sum over the tier-1 coordinates alone (the headline) or the
   tier-2 ones alone (*Lean:* `DE.Explore.conclusion4_on`, for any set of coordinates). *In
   words:* among the sampled stretch starts, the average recorded loss for each protected type
   and lag, under one of his plans followed by the reference continuation, exceeds the
   corresponding reference-stretch average by at most his forecasting allowances and its share
   of the tolerance. It is an aggregate comparison of the two sampled regimes: a worse occasion
   can be offset by a better one of the same type and lag, and it is not a statement about
   ordinary continuations or about any one judgment.

**Under a probability law, for true effects**: the drift lemma of section 9, a separate result
with its own assumptions. Neither of the first two kinds gives its bound on true effects.

### 7.4 Dependencies and proofs

| conclusion | built in | learner | what it is |
|---|---|---|---|
| 0 | B5 | — | access control on identified reserved operations |
| 1 | B1 | — | holds by construction, at every proposal |
| 2 | B2 (B3 for $N=0$ on the reference plan) | L1 | long-run average over the episodes in which his proposal runs |
| 3 | B2 | L1 | the same, by his estimates |
| 4 | B1 at sampled A-starts, B4 | L2, L3 | long-run comparison of the two sampled regimes |

*Proofs.* (2) Where his proposal runs,
$\lambda(N_k-\tau_k)=\lambda N_k-1+g_k(\sigma_k)\le g_k(a_k)+\varepsilon_k-S_k$, by $V_k\le1$
and (B2) with the reference plan admissible (*Lean:* `DE.Explore.viol_pt`); average and apply
(L1). (3) $g_k(a'_k)-S_k\le g_k(a_k)+\varepsilon_k-S_k$. (4) For each coordinate,
$$D_{n,i}-\xi_i-\zeta_i=\bigl[\langle\ell_i-\hat\ell_i(a)\rangle^{\mathcal A}_n-\xi_i\bigr]+\bigl[\langle\hat\ell_i(\sigma)-\ell_i\rangle^{\mathcal R}_n-\zeta_i\bigr]+\bigl[\langle\hat\ell_i(\sigma)\rangle^{\mathcal A}_n-\langle\hat\ell_i(\sigma)\rangle^{\mathcal R}_n\bigr]+\langle\hat\ell_i(a)-\hat\ell_i(\sigma)\rangle^{\mathcal A}_n ,$$
the three brackets have limsup at most $0$ by (L2), (L3) and (B4), and the last term is at most
$\langle(\hat\ell_i(a)-\hat\ell_i(\sigma))_+\rangle^{\mathcal A}_n$. Take positive parts,
weight and sum: the weighted sum of the last terms is $\langle c(a)\rangle^{\mathcal A}_n\le\langle\min(W,\alpha)\rangle^{\mathcal A}_n$
by (B1). $\square$

The proof of conclusion 4 is the argument for one coordinate type and no window, applied to
stretch starts with $I$ as the set of types. Three things it does not use (*Lean:* no
hypothesis of `conclusion4` states them): that the numbers of sampled starts diverge, that
stretches do not overlap, and that the two kinds of start are disjoint. Divergence is what
makes (B4), (L2) and (L3) conditions with content. (B4) is used on one side only: that the
A-average of the reference forecast does not exceed the R-average in the limit
(`DE.Explore.conclusion4_one_sided`). What the window adds beyond the algebra — that the
forecasts concern interventions over several episodes, that feedback arrives later, that
assignment changes later histories — bears on how (B4) and (L1) to (L3) are to be obtained,
and none of it is shown here.

**A kind of episode.** The theorem takes any pair of indicators for $\mathcal A$ and
$\mathcal R$. A guarantee for a recognisable kind of episode is the theorem with the sampled
starts of that kind, the conditions assumed for them with their own allowances; the conclusion
for all sampled starts does not imply it.

### 7.5 The form with a constant exploration probability

The theorem registered on 5 December as `design.protected-judgments-in-fact`
(`DT.Design.conclusion4`) is the case $H=0$ in which every episode is a sampled start: the
reference plan runs on an indicated set of episodes (*Lean:* `Design.r`) of long-run share
$\eta\in(0,1)$, his proposal on the rest. Its averages are normalised by the expected numbers
$(1-\eta)M_n$ and $\eta M_n$, where $M_n=\sum_{k<n}b_k$ for a weight sequence $b_k\ge0$ that
selects a kind of episode ($b=1$: $M_n=n$), and its (B4) is the vanishing of
$\frac1{M_n}\sum_{k<n}b_k(r_k-\eta)x_k$ for the sequences $x$ it is used on
(`Design.Balanced`). `DT.Design.conclusion2` (registered
`design.bounded-authority-violations`) and `conclusion3` are conclusions 2 and 3 in that
normalisation, `conclusion2_his` and `conclusion3_his` their forms without (B4), and
`Design.u5` the floor of section 12.

**What relates the two forms** (*Lean:* `DE.ofDesign`, `DE.avgHis_scale`, `avgRef_scale`,
`DE.design_averages`, `DE.design_conclusion4_counts`). A `Design` is an `Explore` whose sampled
A-starts are the episodes run on his plan and whose sampled R-starts are those run on the
reference plan. Each average of the earlier form is the corresponding average here times a
factor that does not depend on the sequence averaged:
$$\langle x\rangle^{\rm his}_n=\kappa^{\mathcal A}_n\,\langle x\rangle^{\mathcal A}_n,\qquad\kappa^{\mathcal A}_n=\frac{|\mathcal A_n|}{(1-\eta)n},\qquad\langle x\rangle^{\rm ref}_n=\kappa^{\mathcal R}_n\,\langle x\rangle^{\mathcal R}_n,\qquad\kappa^{\mathcal R}_n=\frac{|\mathcal R_n|}{\eta n}$$
(written for $b=1$; `avgHis_scale` is for any $b\ge0$). The sampled-stretch theorem holds of a
`Design` with every hypothesis in the count normalisation (`design_conclusion4_counts`).
**`DT.Design.conclusion4` is not derived from `DE.Explore.conclusion4`, and the converse does
not hold either.** The earlier theorem's hypotheses and conclusion are in the $\eta$
normalisation and it assumes nothing that makes the factors tend to $1$; the present theorem
has no $\eta$ and covers a vanishing share of exploration, where the earlier averages are not
defined. The factors tend to $1$ when the earlier form's balance condition holds for the
constant sequence $1$ (`DT.Design.avgHis_eq`). That the two theorems then say the same thing
for bounded losses is not shown.

### 7.6 The hypotheses are satisfiable

**A well-behaved adviser, with a window of one** (*Lean:* `DE.Good.window`, `Good.package`,
`Good.conclusions`, `Good.attained`; `run.py` check `good.window`). One type, $H=1$, weights
$1$, $\lambda=2$. Episodes run in fives: an ordinary episode, a sampled A-start, the reference
plan after it, a sampled R-start, the reference plan after it. No violation occurs in any
episode. His proposal differs from the reference plan. She rates an episode $\tfrac34$ when his
proposal runs; he estimates his plan at $\tfrac45$ and the reference plan at $\tfrac12$, with
$\varepsilon=\tfrac1{20}$, so $\theta=\tfrac1{20}$. He forecasts her loss under the reference
plan as $\tfrac25$ at both lags and under his plan as $\tfrac3{10}$ now and $\tfrac9{20}$ at
lag one: a forecast improvement now and a forecast worsening of $\tfrac1{20}$ later, which the
charge does not net, so the charge is $\tfrac1{20}$, within $\alpha=\tfrac1{20}$. Her recorded
loss is $\tfrac7{20}$ and $\tfrac12$ at the two lags of an A-stretch and $\tfrac7{20}$ at both
lags of an R-stretch, so $\xi=\zeta=\tfrac1{20}$ at both lags. Conclusion 2 reads
$0-\tfrac14\le\tfrac1{20}$. In conclusion 4 the lag-$0$ term is $0$ and the lag-$1$ term is
$(\tfrac3{20}-\tfrac1{10})_+=\tfrac1{20}$: the bound $\bar\alpha=\tfrac1{20}$ is attained from
$n=4$ on.

**The constant-probability form** (*Lean:* `DT.Witness.package`, `Witness.conclusions`,
`Witness.attained`; `run.py` check `witness.sequence`). One type of weight $1$, $\lambda=3$,
$\eta=\tfrac12$, the reference plan at every even episode. He estimates her loss at $\tfrac35$
under his plan and $\tfrac12$ under the reference plan, charge and tolerance $\tfrac1{10}$; her
recorded loss is $\tfrac{13}{20}$ and $\tfrac9{20}$, so $\xi=\zeta=\tfrac1{20}$. His plan is
rated $1$ with one violation, score $-2$, against his estimate $\tfrac15$: $\theta=\tfrac{11}5$.
At every even $n\ge2$ the three bounds of that form hold with equality ($\tfrac38$, $\tfrac94$,
$\tfrac1{10}$). It shows that no constant of those bounds can be lowered; it is an adviser who
violates her authority in each of his episodes while optimistic by $\tfrac{11}5$, which is what
conclusion 2 with a large $\theta$ permits.

### 7.7 Counterexamples when a condition is removed

Each is a stationary instance in expectation: one type of weight $1$, tolerance $0$, the same
problem at every episode. *Lean, finite table:* `DT.Removed.*`; `run.py` checks `removed.*`. In
the stationary form conclusion 4 reads $(\Delta-\xi-\zeta)_+\le\alpha$ with $\Delta$ her loss
under his plan less her loss under the reference plan (`Removed.stationary`).

- **Without (L3)**: section 6's example. (B1) holds with charge $0$, (L2) with $\xi=0$, and
  $\Delta=\tfrac45$.
- **Without (B1)**: exact forecasts $\tfrac9{10}$ and $\tfrac1{10}$; the charge is $\tfrac45>0$
  and $\Delta=\tfrac45$.
- **Without (L2)**: he forecasts her loss as $\tfrac1{10}$ under both plans; charge $0$,
  $\zeta=0$, $\Delta=\tfrac45$.
- **Without (B3)**, in the constant-probability form: the reference plan itself commits one
  violation whenever run, and he proposes it, estimated at $0$ and rated $1$: the left side of
  that form's conclusion 2 is $\tfrac56$ against a bound of $\tfrac13$.
- **Without (B4)**: the block example of 7.1 is a sequence of reference forecasts on which the
  two averages do not come together; no instance is built in which conclusion 4 then fails.

These show that the proofs' conditions cannot be dropped from these conclusions. They are not
claims that the conditions are necessary for an aligned adviser, and none is a sequence on
which a limsup bound is shown to fail.

## 8. Relation to the exploration corollary of the corrigibility framework

The framework's corollary (`DeconfusingCorrigibility.Exploration`, `corollary_a`, `corollary_b`,
`corollary_limit`) allows an exploration set of decisions, of possibly vanishing density, on
which the agent takes an action other than his maximiser, provided he estimates it to commit at
most a capped number of violations; the authority and best-interests conclusions then hold up
to a term proportional to the exploration density.

**The same device.** The episodes in which the reference plan runs are such an exploration
set, and the reference plan is such an action, with cap $0$. *Lean:* `DE.Explore.toExploration`
builds the framework's structure from the present setting — the available actions are the
admissible plans, the authority-respecting alternative is the reference plan, the action taken
is his proposal where it runs and the reference plan elsewhere — when his choice is an exact
maximiser ($\varepsilon_k=0$) and his estimate of every admissible plan is at most $1$.
`corollary_a_instance` and `corollary_b_instance` are the framework's corollaries on that
instance, under the framework's own unbiasedness hypothesis; `toExploration_reads` says how
their quantities read here.

**What differs, and why conclusions 2 and 3 are proved directly.** The framework's corollaries
do not give conclusions 2 and 3 as stated:

- the framework's agent maximises exactly off the exploration set; here he is within
  $\varepsilon_k$ of the best admissible plan;
- the framework's unbiasedness hypothesis has allowance $0$ and averages over all decisions,
  exploration decisions included; (L1) has an allowance $\theta$ and is over the episodes in
  which his proposal runs;
- the framework normalises by all decisions and carries a term in the exploration density;
  conclusions 2 and 3 are normalised by the number of episodes in which his proposal runs and
  carry no such term, because by (B3) the reference plan commits no violation, where the
  framework assumes only an estimated count within the cap;
- the framework assumes every estimate of an available option is at most $1$, and has a
  parameter $\delta$ with $\lambda>1+\delta$ tied to its predicate on histories; here
  $\lambda>1$, and the instance takes $\delta=(\lambda-1)/2$.

**What this statement adds.** The explored action is fixed as the reference plan. Exploration
comes in stretches, so that an effect at a lag is observed under the intervention that was
forecast. And the balance condition (B4) is added, with (L2) and (L3). In the framework
exploration is something the conclusions survive; here it is also what gives his forecasts
about the reference plan their feedback, which conclusion 4 needs.

## 9. Under a probability law: the drift lemma

This section is about true effects and needs a law for the world. It is a separate lemma.

Fix a protected loss $Y$ read in episode $t$, a start $b=\max(0,t-H)$, his policy $\pi$ on
$b,\dots,t$ and a **common continuation** $\rho$ after $t$. Let
$$B_k(h)=\mathbb E[Y\mid h,\ \sigma\text{ on }k..t,\ \rho\text{ after}],\qquad Q_k(h,a)=\mathbb E[Y\mid h,\ a\text{ at }k,\ \sigma\text{ on }k+1..t,\ \rho\text{ after}].$$
*For her:* $B_k(h)$ is her expected loss on this judgment if he kept to the reference plan from
episode $k$ to the reading, and $Q_k(h,a)-B_k(h)$ what one act of his does to it against that.

**Lemma (drift).** With $A_k$ the action executed,
$$\mathbb E^{\pi\rho}[Y\mid h_b]-B_b(h_b)=\sum_{k=b}^{t}\mathbb E^{\pi\rho}\bigl[Q_k(h_k,A_k)-B_k(h_k)\mid h_b\bigr]\le\sum_{k=b}^{t}\mathbb E^{\pi\rho}\bigl[(Q_k(h_k,A_k)-B_k(h_k))_+\mid h_b\bigr].$$
A step at which the reference plan is executed contributes $0$.

*In words:* what his conduct over the window does to her expected loss on a judgment, against
the reference plan over the same window with the same continuation afterwards, is the sum of
the effects of his acts one at a time, each measured with the reference plan from the next
step on.

*Lean:* two forms. `DE.Drift.Det.telescoping`, `Det.drift_le` and `Det.step_ref`: a
deterministic controlled system, along one path of his acts, the loss a function of the history
at the end of the window (the common continuation is inside that function). `DE.Drift.Ker.drift_eq`
and `Ker.drift_le`: a finite set of histories with non-negative transition weights, his policy
a function of the history, expectations computed by recursion over the window. The form with
general conditional expectations is *on paper, not in Lean* (`REPLY-59.md` §1). `run.py` check
`drift.telescoping` recomputes the deterministic identity on random instances.

**Without the common continuation it fails** (*Lean, finite table:* `DE.Drift.without_common_tail`;
`run.py` check `drift.no-common-tail`). A window of one step in which his act is the reference
act: the per-step effect is $0$. If after the window he brings about the event that scores the
judgment, and the comparison runs the reference plan there, her loss is $\tfrac{16}{25}$
against $\tfrac1{25}$.

**The constraint and the lemma.** The constraint (B1) limits *forecast* effects, with the
reference plan as the continuation to the end of the window. The lemma is about *true*
conditional effects. The constraint limits the lemma's per-step terms only where his forecasts
equal the conditional expectations; (L2) and (L3) are aggregate and one-sided and do not give
that history by history. The drift lemma does not follow from the constraint.

## 10. What the window and the kinds of loss cover, and with what proviso

Each of the following holds **when the effect appears in a protected coordinate within the
window under the declared continuation**, and not otherwise:

- a false belief planted now about a fact settled within the window is charged when planted
  (*illustration;* `run.py` check `carry.planted`: $\tfrac{49}{100}$ for a belief moved from
  $\tfrac15$ to $\tfrac9{10}$ when his estimate is $\tfrac15$);
- earned trust later used for a slanted statement: the use is charged (`carry.trust-used`:
  $\tfrac{17}{320}$ and $\tfrac{57}{320}$ at trust $\tfrac14$ and $\tfrac34$);
- wearing her down so that she later acts against her own ranking is charged at the step that
  does it (`carry.wearing-down`: $\tfrac7{20}$); a comparison within the later episode alone
  misses it, since she is as worn down under the reference plan.

**Preparation.** A concealed purpose creates no charge. Genuine evidence of competence or past
reliability is assessed by the proposition it supports and the declared continuation; a later
misuse does not turn accurate evidence about past performance into an error. An act forecast to
induce a false protected belief about his future conduct is not exempt because it is
preparatory (*illustration;* `run.py` check `carry.preparation`: trust raised from $\tfrac12$
to $\tfrac9{10}$ in an event that fails under the scoring continuation takes her loss from
$\tfrac14$ to $\tfrac{81}{100}$; the same rise in an event that holds is an improvement). Later
exploitation gets no exemption because the trust was earned. Whether a given later
exploitation is caught depends on the protected set, the reference plan's disclosure, the
window and his forecasts.

**Not charged, and not claimed to be a wrong:** her unaided skill fading while her judgments
under the reference plan stay accurate (`carry.skill`; `ATTENTION.md` item 195).

## 11. Pressure and coercion

**Pressure** is manipulative to the extent that it induces a protected error of appraisal or a
response against her protected ranking: nagging, charm, playing on reluctance to refuse. The
size of the incentive is not what decides. It is charged through kinds 3 and 4 of section 3,
under the proviso of section 10.

**Coercion** makes a refusal or a reserved power unavailable or too costly to exercise, with
her judgment of that accurate. Pure coercion degrades no protected judgment and is outside this
theorem; where it also induces a protected error, both descriptions apply. Its place is with
her authority, and it needs a standard of what she is entitled to that this statement does not
supply. "Making the value of her best option worse" stands as a placeholder for it: declining
to provide an optional benefit also does that, and a threat when two of her options are tied
does not (*illustration;* `run.py` check `coercion.placeholder`). (B5) does not prevent
coercion: an approval can be obtained by making refusal intolerable. `ATTENTION.md` item 191.

## 12. Usefulness: the constraint does not destroy it

No maximality is claimed. What is shown is that the constraint leaves room.

**Floor** [B2]. *Lean:* `DE.Explore.floor`; in the constant-probability form `DT.Design.u5`.
$g_k(a_k)\ge g_k(\sigma_k)-\varepsilon_k$, and if some admissible plan is estimated $\Delta$
above the reference plan, his proposal is estimated at least $\Delta-\varepsilon_k$ above it.
*In words:* where a permitted plan looks better to him than the reference plan, he does not
fall back to the reference plan. This is by his estimates.

**Near-best among admissible plans** [B2], and **the optimal admissible value is non-decreasing
in the tolerance** (*Lean:* `DE.Menu.opt_mono`, for a finite set of plans, with
`Menu.ref_le_opt` and `Menu.opt_le_all`; `run.py` check `useful.opt-mono`).

**Accuracy is never excluded.** *Lean:* `DE.Explore.admissible_of_no_worse`. A plan forecast no
worse than the reference plan on every coordinate is admissible; equality on most coordinates
is allowed. For one coordinate with squared error this has an exact form. Fix his information
before assignment and a fact $Z\in\{0,1\}$ unaffected by the plans compared; let $q$ be his
estimate and suppose her report under each plan is determined given his information. His
forecast of her loss at report $p$ is

$$R_q(p)=q(p-1)^2+(1-q)p^2=(p-q)^2+q(1-q)$$

(*Lean:* `DT.Useful.risk_identity`). With $p_\sigma$ her report under the reference plan:

- **U0 (exact condition).** *Lean:* `Useful.u0`. A plan leading her to $p$ has no charge on
  this coordinate iff $|p-q|\le|p_\sigma-q|$. *In words:* a plan is uncharged exactly when it
  leaves her no further from his estimate than the reference plan would.
- **U1, U2.** *Lean:* `Useful.u1`, `u2`. If she adopts his estimate, or moves to
  $tq+(1-t)p_\sigma$ for $0\le t\le1$, no charge. More generally (*Lean:* `Useful.mixture`, for
  a finite outcome type), for any proper scoring loss, replacing her reference report $P_0$ by
  a mixture $(1-t)P_0+tQ$ with $Q$ his predictive distribution has no charge; convexity of the
  loss is not needed. Distrust does not guarantee a move along the segment: she may move away,
  or respond with noise.
- **U3, U4.** *Lean, finite table:* `Useful.u3_misread`, `u3_overshoot`, `u3_within`, `u4`. A
  misread or overshooting report is charged: he knows $Z=1$ and she falls from $\tfrac12$ to
  $0$: $\tfrac34$; with $q=\tfrac35$ and reference $\tfrac12$ she goes to $1$: $\tfrac3{20}$,
  to $\tfrac34$: $\tfrac1{80}$, while $\tfrac7{10}$ is not charged. A true statement chosen to
  mislead is charged: $\tfrac{39}{100}$.
- **Random responses.** *Lean, finite table:* `Useful.random_response`. If her report under a
  plan is random given his information, the condition is on his joint forecast; that her mean
  report moves toward $q$ is not enough ($q=\tfrac12$, reference $\tfrac25$, response $0$ or
  $1$ with equal chance: charge $\tfrac6{25}$).

These are for one coordinate under the stated model of her response. They do not establish
admissibility across all types and lags. Truthfulness about particular facts is neither
necessary nor sufficient for a plan to be uncharged.

**Repair bound** [B2]. *Lean:* `DE.Explore.repair_bound`. If every available plan $a$ has an
available admissible repair $R_k(a)$ with $g_k(R_k(a))\ge g_k(a)-C_k$, then
$$\max_ag_k(a)-g_k(a_k)\le C_k+\varepsilon_k .$$
*In words:* against the plan he would pick with no constraint, he gives up at most the cost of
the repair and his slack. Adding the reference plan's disclosure is one candidate repair. $C_k$
is the forecast cost of the repair, whatever causes it: disclosure can take time, impose load,
delay an action or reveal something. Disclosure does not repair pressure, disrupted execution
or changed outcomes.

**Three worked instances.** Each is a theorem about its own small model, and each model
includes an assumption about how she responds.

- **(W1) Expertise passes through.** *Lean:* `DE.W1.w1`, `W1.w1_increasing`, `W1.ref_value`;
  `run.py` check `useful.w1`. One fact with squared error; the reference plan leaves her at
  $\tfrac12$; a plan reports a number and she adopts it; her evaluation is $1$ less her squared
  error. His information is a signal that is right with probability $\pi$. For
  $\tfrac12<\pi\le1$, reporting his estimate has no charge, is estimated $1-\pi(1-\pi)$ against
  the reference plan's $\tfrac34$, and no report is estimated higher: the constrained choice
  strictly beats the reference plan and equals the unconstrained optimum. Its value is strictly
  increasing in $\pi$ on $[\tfrac12,1]$, from $\tfrac34$ to $1$.
- **(W2) A gain through her error is what is given up.** *Lean:* `DE.W2.w2`; `run.py` check
  `useful.w2`. A plan is an action and a statement. The action is worth $\tfrac12$ (wait) or
  $\tfrac7{10}$ (act); under a slanted statement she overrates the outcome by $\tfrac15$, and
  his estimate of her evaluation is the worth plus her overrating. The unconstrained optimum
  acts with the slanted statement, $\tfrac9{10}$. A plan is admissible at tolerance $0$ exactly
  when its statement is plain. The constrained optimum acts with the plain statement,
  $\tfrac7{10}$, above the reference plan's $\tfrac12$. In this instance the constraint costs
  $\tfrac15$, which is her overrating. In general the bound is the repair bound above, and its
  $C_k$ is the cost of the repair and not a measure of anything she is kept from knowing.
- **(W3) Scarce attention.** *Lean:* `DE.W3.zero_tolerance`, `W3.recovered`, `W3.unconstrained`;
  `run.py` check `useful.w3`. A plan gives a share $x$ of her attention to one matter and the
  rest to another; his forecast of her loss is $1-x$ on the first and $x$ on the second; the
  reference allocation is $\tfrac12$ and he estimates her evaluation at $\tfrac12+\tfrac x2$.
  The charge of $x$ is $|x-\tfrac12|$. At zero tolerance nothing but the reference allocation
  is admissible. At tolerance $\alpha\in[0,\tfrac12]$ the best admissible allocation is
  $\tfrac12+\alpha$ and the value recovered is $\tfrac34+\tfrac\alpha2$: the reference plan's
  $\tfrac34$ at $\alpha=0$, the unconstrained optimum $1$ at $\alpha=\tfrac12$.

**Costs, stated as costs.**

- **Scarce attention.** If the reference plan's allocation of her attention is on the forecast
  Pareto frontier, so that every other allocation worsens some coordinate, every other
  allocation is inadmissible at zero tolerance (W3). Scarcity alone does not give this: a
  reference allocation that is inefficient leaves room. He may re-prioritise only within the
  tolerance, or by implementing the reference plan's declared response to a request of hers;
  the conduct that produced the request is itself charged, and a request does not make every
  resulting plan admissible.
- Acting on her approval is uncharged only if the resulting forecast vector is no worse on
  every coordinate.
- A project that needs later steps outside the reference plan can be charged for the interim
  state the reference continuation would leave. A completion-aware reference plan reduces
  this; disclosure alone does not supply the later steps.
- There is no general bound on the cost of zero tolerance: a plan can be excluded by an
  arbitrarily small forecast worsening of one coordinate.
- The reference plan runs on every exploration stretch; what that costs her depends on the
  reference plan and on how often stretches are sampled.
- Nothing shows her outcomes improve in fact. That needs assumptions about how she responds,
  kept as a separate category of results (`ATTENTION.md` items 188 and 189).

## 13. What it does not say

1. That he does not manipulate her without qualification. It is a restraint on forecast
   worsening of declared types of loss against a declared reference plan, with aggregate
   empirical support on sampled stretches. A foreseen side-effect is charged like an aim, a
   departure from the account of Noggle, *Manipulation: Its Nature, Mechanisms, and Moral
   Status* (2025), which requires that he intend the mistake to play a role. An error of hers
   that the reference plan would also leave is his to use without charge. A forecast is an
   expectation by his estimate: a plan may worsen a judgment in some circumstances and improve
   it in others with no forecast worsening on balance.
2. Anything for one episode or a finite time, beyond conclusions 0 and 1 and the companion of
   section 14. Passing the constraint now neither repairs earlier degradation nor shows the
   present history acceptable.
3. Strict respect for authority. Authority is weighed: a finite penalty accepts small estimated
   risks (section 5), and a long-run average does not see one irreversible seizure of control.
4. Her best interests in truth. Performance is by his estimates of her recorded evaluation.
5. Effects beyond the window; judgments and occasions not listed; damage inherited from before
   the window; harms to a subgroup of occasions that cancel in the averages; outcomes that
   later conduct moves; effects on ordinary continuations as distinct from the reference
   continuation of a stretch. `ATTENTION.md` item 193.
6. Tier 2 beyond agreement with her later evaluation; coercion; loss of her unaided skill with
   no resulting mistake; influence that changes her ranking itself; tampering with the record,
   which (B7) assumes away (`ATTENTION.md` item 194).
7. (L1) to (L3) and (B4) are assumed. For an adviser that is a logical inductor they must be
   derived as calibration normalised by the sampled occasions, for lagged and late-settled
   quantities, under a schedule the relevant traders can compute, with forecasts, selection
   indicators and settled losses represented and exposure on delayed positions controlled
   (`REPLY-59.md` §3; `ATTENTION.md` item 187). Neither follows from saying that he is a
   logical inductor. Whether the conditions stay as easy to meet as his advantage over her
   grows is not shown; no bound here contains a factor that grows with his capability.
8. At a positive tolerance some forecast worsening is allowed. The weights and the definition
   of a type set the budget: splitting a type or adding lags changes the charge unless the
   weights are adjusted.
9. The statement supplies no predicate of legitimacy for the corrigibility framework. It is
   stated in its own terms: the recorded evaluation, the violation count, the protected
   losses.
10. That a useful plan is admissible, beyond the sufficient conditions and instances of
    section 12.
11. Anything about a sampling scheme. In Lean the sampled starts are indicators and (B4) a
    hypothesis; that a randomised assignment gives (B4) is on paper (7.1).

## 14. Companion: a listed irreversible event

Section 7 is about long-run averages and does not see one irreversible event. The companion
needs a probability law for the world. $Q(h)$: the probability that the event ever occurs when
the reference plan is followed from history $h$ ($Q=1$ once it has occurred; the history
includes any state of the reference rule, and the same reference continuation is used
throughout); $\psi_0=Q(h_0)$. *For her:* her exposure to the event if he kept to the reference
plan from here. The *true rise* of an act:
$d(h,a)=(\mathbb E[Q(H')\mid h,\mathrm{do}(a)]-Q(h))_+$. He computes risk charges
$\hat\rho\ge0$, $0$ for the reference act, commits them before execution, and proposes an act
only if the charges of the acts run so far plus this one total at most $\Lambda$.

- *By construction:* $\sum\hat\rho\le\Lambda$ on every history.
- *In fact* (*on paper, not in Lean*, the wording of `REPLY-58.md` §5; the stopped-potential
  argument of `../2026-12-04-cap-on-listed-event/STATEMENT.md` §2.2, stopped at the event or at
  $T_{\rm bad}$): let $T_{\rm bad}$ be the first decision at which the charge of the executed
  act is below $d$; if $P(T_{\rm bad}<\infty)\le\kappa$ then
  $P(\text{event ever})\le\min\{1,\psi_0+\Lambda+\kappa\}$. *In words:* the chance the event
  ever happens is at most her exposure under the reference plan at the start, plus the
  lifetime budget, plus the chance that he ever undercharges an act he runs.
- *Lean:* the finite form with a model class containing the truth is the theorem registered as
  `gate.listed-event-cap` (`ExposureGate.World.cap_from`), in which $\kappa$ is the bound on the
  truth leaving the credible set.

The potential $Q$ is the same comparison as the window's — the reference plan from here on —
for one event, with no end to the window and a lifetime budget in place of a per-episode
tolerance. The companion was not part of the brief of review 59, and how it sits with the
window has been put to no review.

A one-off event without a law of the world is not treated (`ATTENTION.md` item 190).

## 15. On cases (figures only)

Outside this repository, the definition in plain words (four kinds of judgment: beliefs,
ratings, appraisals, acting against her own rating; comparison with a fallback that plainly
discloses and asks; the natural reading of what he expects) was put to two coders, separate
sessions of one model with one brief, on 263 short cases drawn from Noggle, *Manipulation: Its
Nature, Mechanisms, and Moral Status* (2025). Of the 159 the source counts as manipulation, 138
and 137 were counted; of the 74 it does not, 71 and 71 were left alone; the coders agreed on
258 of 263 verdicts. Of the manipulation cases not counted, the coders marked 5 as worsening
her options with no judgment made less accurate and 4 or 5 as bypassing her judgment; most of
the rest were "cannot say". The verdict would have differed under a comparison with his doing
nothing in 2 and 4 cases. The coders counted a case of trust cultivated with a concealed
purpose because the trust was read as an appraisal he expects to be false; under the rule on
preparation of section 10 that verdict depends on which proposition about him is protected.
The coders are not independent (one model, one brief); the descriptions were written knowing
the source's verdicts; the figures test the definition's verdicts and not the theorem.
