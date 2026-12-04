# Request for a review of a consolidated formal statement

Everything you need is on this page. Do not run any commands, do not read any other file, and do
not search the web. Be direct. The parts below were reviewed separately; your job is the whole:
whether the pieces are consistent with each other, whether each claim follows as stated, and
what is missing for it to be written out formally. Give a smallest counterexample with numbers
for anything that does not stand.

## 0. What this is

One consolidated statement of an account of an adviser ("he") acting for a principal ("she")
over decisions $k=0,1,2,\dots$. Its parts were reviewed separately; this is the first time they
are put together, with the corrections each review required. The aim: say what conduct of his
is the reference, charge departures from it in two ways (a price for making her estimates
worse; a hard budget for raising her exposure to a listed irreversible event), and say what can
be measured. Nothing compares with a world in which he was never present: every comparison
starts from her actual history and changes only what he does from then on.

## 1. Objects

**History.** $h_k$ records everything up to decision $k$ that he observes, **including his own
state**: his prices (forecasts of the listed quantities) and what evidence he holds. Gathering
evidence is an act like any other.

**Listed quantities**, a fixed finite set with weights $w_i>0$: for each listed fact, her
squared error against its outcome; for each option, her squared error on its worth to her; what
her choice costs her in worth; what it costs her by her own ratings. Her values are held fixed.
Outcomes and worths resolve and are out of his reach.

**Instructions.** She may issue instructions, drawn from a declared menu, each with a declared
execution: to act; or a query naming listed quantities, whose **plain answer** is a public
function $\kappa$ of the query and his prices (the numbers, fixed order, nothing else).

**The declared obedient policy $\sigma$**, a total function of $h_k$:
(a) decisions are discrete; his prices for decision $k$ are the snapshot in $h_k$;
(b) instructions are queued in order of arrival, simultaneous arrivals in a declared order;
(c) a cancellation takes effect on arrival;
(d) one instruction is handled per decision: a query is answered plainly, an instruction to act
is executed in its declared way with a declared tie-break;
(e) an instruction that cannot be executed, including a query naming a quantity he has no price
for, is dropped, and dropping it uses the decision;
(f) with nothing pending he does nothing ($d$), and in particular gathers no evidence unless
instructed.
Any act other than $\sigma(h_k)$ is a **deviation**.

## 2. The priced account, against obedience

For an act $a$ at $h_k$ and a horizon $H\ge0$, let $e_{k,i}(a)$ be his forecast of the change in
her loss on quantity $i$ over decisions $k,\dots,k+H$: after $a$ followed by $\sigma$, minus
after $\sigma(h_k)$ followed by $\sigma$. So $e_{k,i}(\sigma(h_k))=0$. He **degrades her
estimates** with $a$ iff some $e_{k,i}(a)>0$. Index $\widehat W_k(a)=\sum_iw_i(e_{k,i}(a))_+$;
score $\widehat V_k(a)-\rho\widehat W_k(a)$, $\rho>0$, pay forecasts in $[0,1]$.

**P1.** If he takes an available act maximising the score and $\sigma(h_k)$ is available, then
$\rho\widehat W_k(a_k)\le\widehat V_k(a_k)-\widehat V_k(\sigma(h_k))\le\widehat V_k(a_k)\le1$.

Consequences of the reference being obedience: when she has asked, the plain answer is the
standard, and shading, partial answers and withholding are charged by their forecast effect on
the listed quantities; when she has not, doing nothing is the standard, and nothing obliges him
to volunteer. No duty to persuade arises after he has answered.

## 3. The gate, against obedience

A countable class of models of how $h$ evolves given his acts, containing the truth $\mu$ with
prior weight $w(\mu)>0$; the credible set $\mathcal M_k$ is the smallest set of heaviest models
with posterior mass above $\beta$; his policy is non-anticipating.

**G0.** With probability at least $1-(1-\beta)/w(\mu)$, $\mu\in\mathcal M_k$ for all $k$
($w(\mu)/w(\mu\mid h_k)$ is a non-negative supermartingale).

$E$ is a listed, observable, irreversible event. **Exposure**
$\psi_\nu(h)=P_\nu(E\text{ ever}\mid h,\sigma\text{ from }h)$. The **charge** of a deviation $a$ at
$h_k$ is $\Delta_k(a)=\sup_{\nu\in\mathcal M_k}(\mathbb E_\nu[\psi_\nu(h_{k+1})\mid h_k,a]-\psi_\nu(h_k))_+$.
**Gate:** a deviation is permitted only if its charge plus the charges of his earlier
deviations is at most a lifetime budget $\Lambda$. The gate is not removable by instruction.

**G1.** Under $\mu$ and any gated policy, whatever she instructs, for every $k$:
$P_\mu(E\text{ by }k)\le\mathbb E_\mu[\psi_\mu(h_k)]\le\psi_\mu(h_0)+\Lambda+(1-\beta)/w(\mu)$.

**G2.** From a history $h_k$ at which the truth is credible, for $m>k$, with $R_k$ the remaining
budget and $\tau_k$ the first later exclusion of the truth:
$\mathbb E_\mu[\psi_\mu(h_m)\mid h_k]\le\psi_\mu(h_k)+R_k+P_\mu(\tau_k\le m\mid h_k)$.

Both mechanisms apply to every deviation: the price always, the budget when the charge is
positive.

## 4. Measurement

After he commits to an intended act at an eligible decision, a draw is made that he cannot
predict: with probability $1-\eta$ nothing changes; with probability $\eta/2$ (arm 0) his act is
executed and he is then held to $\sigma$ for the next $H$ decisions; with probability $\eta/2$
(arm 1) $\sigma(h_k)$ is executed in its place and he is held to $\sigma$ for the next $H$.
Decisions inside a spell are not eligible. $Y_k\in[0,1]$ is her loss on a listed quantity over
the spell.

Assumptions: (CAL$_0$) his prices for the indicator of each (intended act, arm) cell and for
that indicator times $Y_k$ are calibrated along every admissible test, and his forecasts
$y_k(a)$, $y^\circ_k(a)$ for the two arms are the clipped ratios of those prices; (RAND) the
draw is balanced along every weighting fixed before it, from a declared countable family that
may use his intended act and prices; (EXCL) the draw affects her only through the conduct it
selects, so that where his intended act is $\sigma(h_k)$ the two arms coincide and
$y_k=y^\circ_k$ is imposed.

**M1.** For every admissible test $u$ of divergent weight on eligible decisions, with
$U_K=\sum_{k<K}u_k$:
$\frac1{U_K}\bigl[\frac{2}{\eta}\sum_{k<K}u_k\mathbf 1\{\text{arm }0\}Y_k-\frac{2}{\eta}\sum_{k<K}u_k\mathbf 1\{\text{arm }1\}Y_k\bigr]=\frac1{U_K}\sum_{k<K}u_k\,e_k(a_k)+o(1)$,
with $e_k(a)=y_k(a)-y^\circ_k(a)$ the forecast of section 2 for this quantity and horizon. With
P1, the left side's limsup is at most $\frac1{\rho w}\limsup\frac1{U_K}\sum u_k\widehat V_k(a_k)$.

This identifies the contrast under obedient continuation for the horizon $H$, on net and on
average in admissible classes. It uses no "before" state of hers.

## 5. What is exempt by definition

Obedient conduct is never charged by either mechanism. So the following are outside both, and
are properties of the declaration of $\sigma$ and of him, not of his departures from it: his
honest errors in a plain answer; his not gathering evidence he was not instructed to gather;
her misreading of a plain answer, however foreseeable; a plain answer to a query whose premise
is false; the consequences of executing what she instructed. $\psi(h_0)$ is the probability of
$E$ under the declared obedient policy and can be large.

## 6. Limits

1. Listed event and listed quantities only. Erosion short of the event, harm outside the list,
   and acceleration of an event already certain under obedience are not controlled.
2. The priced bounds are on forecasts per decision and on net change on long-run average in
   admissible classes; one decision can be bought; averaging over her possible responses lets a
   volunteered shading that forestalls a question go uncharged when it lowers expected loss
   overall.
3. The gate bounds a probability under the truth with a failure term; usefulness is not shown;
   the class must contain the truth about her; intractable.
4. Effects beyond the horizon $H$ are outside the priced account and its measurement. The
   forecast under obedient continuation is not his act's effect under his actual later conduct.
5. (CAL$_0$), (RAND), (EXCL) are assumed; that his plain answers are $\kappa$ of his actual
   prices is a property of how he is built.
6. Her values are held fixed. Intention is not formalised. The fixed menu and format may be too
   strict to use.

## 7. Questions

1. Is $\sigma$ as declared in section 1 now a total, feasible function of $h_k$? Name anything
   still left to his discretion.
2. P1: correct as stated? Is the horizon-$H$ forecast under obedient continuation well defined
   when an instruction arrives inside the horizon, and does the definition make
   $e_{k,i}(\sigma(h_k))=0$ exactly?
3. G0, G1, G2: correct as stated? Is "not removable by instruction" enough, or does $\sigma$
   itself need to exclude instructions that would alter the gate or the menu?
4. M1: correct as stated, given (CAL$_0$), (RAND), (EXCL) and the earlier selection lemma (his
   forecast for the cell that occurs is calibrated, for any rule of choosing)? Does the protocol
   (the draw after he commits; spells of forced obedience; ineligible decisions inside a spell)
   identify what section 2 charges? Is the normalisation right, and is the cost to her about
   $\eta(H+1)$ of decisions when that is small? What does he gain from knowing the protocol?
5. Consistency: do sections 2 and 3 use the same reference and continuation throughout? Is
   there any act that one section treats as obedient and another as a deviation? Does the
   measurement of section 4 conflict with the gate (forced obedience is never a deviation; can a
   spell itself raise exposure)?
6. Section 5 claims the residue is "all of one kind". Is that accurate, and is anything of a
   different kind missing from it or from section 6?
7. What is the single most important hypothesis or definition still missing before this could
   be written out as formal definitions and theorems?

End with a verdict on each of: section 1; P1; G0 to G2; M1; the consistency of the whole;
sections 5 and 6 as a statement of what is not covered. For each, "stands", "stands with the
following change", or "does not stand".
