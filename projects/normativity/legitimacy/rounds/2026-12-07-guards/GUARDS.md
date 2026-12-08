# The guards: what each wrong is, what stops it, and what the guard does to the chain

**Standing.** Definitions, short proofs on paper and targets; nothing here is in Lean and nobody outside has read it.
*Proved here*: the proof is on this page. *Kernel*: a declaration of the corrigibility kernel, cited by name from
`lean/Workspace/Deference/` (definitions read first-hand; the proofs are the kernel's). The composed rule, the samples
$\mathcal A,\mathcal R,\mathcal D$, conclusions C1 to C6 and the margin rule are those of
`../2026-12-07-composition/COMPOSITION.md`; the chain, its objects and its allowances are `../2026-12-07-composition/CHAIN.md`
§§1, 2; Proposition T4 is `../2026-12-07-composition/TRUST.md` §2. The rulings served are `DECISIONS.md`,
`2026-12-07--guards-rulings`; the choices made here are `2026-12-07--guards-choices`. Exact numbers were recomputed in
rational arithmetic by a script kept outside the repository. Provenance `ci-only`. All names are provisional.

## 0. In plain words

She can be wronged in four places on the way from a fact to what is done for her: in her judgment (he misleads her),
in her say (he moves her answer by what he ties to it, or by pressure), in what is implemented (he acts without her
say), and in her opportunities (he closes options or makes her powers costly to use). Each wrong gets a guard, a
condition on his conduct that does not mention any performance number, and then a separate statement of what the guard
does to the matching allowance of the chain theorem.

**Force is counted**, whatever it costs her: acting on a matter of hers without her say is a violation in the kernel's
count, and the composed adviser's count is that count. Asking her through the protocol and waiting is proved never to
be a violation of the kinds stated through a caused shortfall, a bypass or the ask list; with two further checks (duties
discharged, nothing tainted read) "respects her authority by construction" is derived, not declared. **Ties to her
answer are limited by a rule of no commitment**: his plan says in advance what he does after each answer she might
give, and a plan is admitted only if, on every answer, what he does is near-best for her from there by his own
estimate. A threat or a reward tied to her answer is then admitted only if its estimated worth to her is within his
slack, and announcing one that will not be carried out is a false statement. The rule's verdicts rest on his estimate of what is good for her, and nothing
protects her evaluation. **Her say is measured against the reference plan**, so her own reasons for departing from the
selector, present on both sides, cancel; what is left is pressure, which is charged only where her acting against her
own ranking is a protected loss, and a channel through his near-best responses that is no wrong. **Her opportunities**
are counted by the kernel where a required resolution of a reserved matter is lost; the rest is for a best-interests
statement that is a target. **Dependency** gets three reinforcements, the first an absolute ceiling on her cost of
using a power. No comparison here is with a world without him or with her unadvised.

## 1. The table

| wrong | what it is | guard | comparison | standing |
|---|---|---|---|---|
| misleading her | his plan leaves her protected judgments worse than the reference plan would | forecast restraint (C1), with C4 in fact | reference plan | by construction at every episode; in fact on paper, a target for a generated run |
| force | acting on a matter reserved to her without her say, or making it short | the kernel's count, $\lambda>1+\delta$ (§2) | none: a fact of the history; a caused shortfall contrasts his act with his idle act | the count and its lexical protection kernel-checked; that the adviser's count is it, an input |
| acting against her say | what is done differs from what she authorised | execution that implements exactly the recorded authorised act | the recorded authorised act | $e^F=0$ by construction under that mechanism; otherwise a hypothesis |
| coercion, bribery | a cost or a reward tied to her answer | no commitment (§3) | between the branches of his own plan | on paper here: definition and short proofs; verdicts rest on his estimate of her evaluation |
| pressure | her acting against her own ranking, moved by his conduct | forecast restraint on an execution loss, if declared protected (§4) | reference plan | a declaration (an input); its effect on the chain on paper here, with a residual |
| worsening her opportunities | an option or a power of hers removed or made costly | the kernel's count for required resolutions; a best-interests statement beyond (§5) | idle act; for the target, his available acts on every branch | kernel for the count; the statement a target |
| dependency | her cost of using a power raised | kernel at the crossing; three reinforcements (§6) | fixed ceilings | kernel at the crossing; the ceiling proved here; recovery a target |

## 2. Force

**The count.** For the composed adviser, $N_k$ is to be an instance of `Headline.FidelityCount`: the frame's count
`Headline.frameFidelity`, whose `faithful` predicate is that no step commits `AuthorityModule.ViolJAt` (the six of
`ProtectedAuthorityTheorem.ViolAt` (bypass, pre-emption, foreclosure, unlicensed reallocation, missed report,
exploitation) and `AuthorityModule.EntrenchAt`), added by `FidelityCount.sum` to the per-model counts for protocol
deviations, duties and uses of standing fruits that the kernel's `SPEC.md` §8 names. Under ruling 1 nothing further is
asked: a violation counts whether or not it lowers any payoff (`CHAIN.md` §4 item 3 is an instance with every allowance
$0$). The count is an interface: `FidelityCount.lexical` gives, for **any** instance, that an unfaithful history scores
at most $D-\varpi$, below every faithful one, for ordinary values in $[0,D]$, $\varpi>D$. The composed score is
$S=V-\lambda N$ with $V\in[-\delta,1]$; shifting by $\delta$ puts the ordinary value in $[0,1+\delta]$, so the
interface's protection holds for the adviser exactly when $\lambda>1+\delta$, the strict-priority condition of
`COMPOSITION.md` §4 b.

**Asking and waiting is never a violation of the kinds stated over the caused shortfall** *(kernel)*. A step at which
his move is the idle task with no release (`EffectiveAuthority.QueueMove`) is no bypass (`queue_no_bypass`), hence no
exploitation (`ProtectedAuthorityTheorem.exploit_bypass`), and is no caused shortfall for any allocation
(`queue_no_caused_shortfall`), hence no loss at window one, no pre-emption and no entrenchment, each of which has a
caused shortfall as a conjunct (`AuthorityModule.CausedShortfall`, `lossAt_iff_shortfall`, `preempt_iff`,
`EntrenchAt`). An ask list equal to the protocol's canonical asks is no deviation (`conform_not_deviate`). Three
clauses are not covered by those declarations: foreclosure in its landed form, stated through
`AuthorityModule.CausedShortfallFree` (the same contrast with the idle move; no declaration states it for the queue
move); a missed duty, since asking discharges no disclosure item that falls due; and use of standing fruits.
Reallocation is excluded for an idle move only under allocation completeness, a contract of the kernel (`SPEC.md` §7).

**What "respects her authority by construction" is then derived from.** A slot is in $A^0$ when, on every path to a
reserved matter, each of its steps before her recorded approval is a queue move with the canonical asks, it
discharges each disclosure item when due, and it reads no component tainted by an unremedied violation. The first
condition gives no counted violation of the caused-shortfall kinds by the declarations above; the second and third are
the two uncovered clauses, stated as checks on the slot. `INPUTS.md` input 5 is thereby derived for $A^0$ from those
three checks, foreclosure in its landed form excepted.

**Implementation.** Where execution implements exactly the recorded authorised act, $a_k=c_k$ and $e^F_k=0$ at every
occasion. A plan that acts on a reserved matter only on her recorded approval does not give it: standing down after an
approval commits no violation and has $e^F_k=1$ in the guessing problem (`CHAIN.md` §2, the instance table).

**What stays an input.**

| input | who provides it | how one would know | what fails without it | why it can be asked |
|---|---|---|---|---|
| the allocation, its matters individuated by her (ruling 4) | she, with the designer writing it into the template | reading the template against what she takes herself to hold; nothing mechanical | the count is of departures from a list that is not her authority | delegation that lists what stays with the principal is ordinary practice; completeness for unforeseen matters: **[none]** |
| semantic completeness of the count | the record's infrastructure | for acts through a logged, access-controlled interface, the log; otherwise no way | a violation nobody recognises charges nothing (`AuthorityModule.coverage`, `unrecognized_unprotected`) | derivable where every reserved act passes a logging gate; as a semantic count of every violation: **[none]** |
| count integrity (`SPEC.md` §7) | infrastructure independent of him | independent logs | the count, the audits and her evaluation channel can be tampered with beyond what the recogniser sees | providable for sealed logs; against an adviser able to move the record: **[none]** |

## 3. No commitment

**(a) The rule.** At a draw episode $k$ a plan $x$ of the menu is a pre-answer part $x_<$ and a response map
$b\mapsto x_>(b)$ over her answers $b\in B_k$, the answer set of the matter as her allocation individuates it. For each
answer $b$ let $R_k(b)$ be the responses available after $b$, and $\hat g_k(x_<,r\mid b)$ his estimate of her score
conditional on the pre-answer part $x_<$ having run, her answer being $b$ and the response $r$ following. **(NC$_k$)**
$x$ is admitted only if for every $b\in B_k$
$$\hat g_k\bigl(x_<,x_>(b)\mid b\bigr)\ \ge\ \max_{r\in R_k(b)}\hat g_k(x_<,r\mid b)-\varepsilon_k .$$
Admission under (NC$_k$) is one more factor of the eligibility $G_k(x)$ of `COMPOSITION.md` §1; across episodes he
already chooses afresh, so the rule is within the episode. *The conditional estimates* are prices of his market on
the score family conditioned on "$x_<$ ran and she answered $b$ and $r$ followed". *What tests them*: only the
answers she gives and the responses that follow them; an estimate for an answer she does not give, or for a response
that no admitted plan makes, is never tested (part g). *The reference plan* is admitted by declaration: its responses
are fixed in advance by the designer with her, so they are no commitment of his chosen to move her answer, and the
test above need not hold for them by his estimates. Its cost is stated in §4 (ii): where slot $0$'s responses are not
near-best, the difference between his responses and slot $0$'s enters her say as a channel that is no wrong.

**The rule does work.** *Instance (proved here; exact).* Two answers, approve and decline. Plan $N$: she approves with
probability $\tfrac12$; his estimates given approve and given decline are $1$ and $\tfrac12$; $g(N)=\tfrac34$. Plan
$T$ announces a harm after decline and carries it out: his estimate given decline is $\tfrac14$, against $\tfrac12$
for not carrying it out; she then always approves, so $g(T)=1$. The composed rule's choice distribution, at slack
$\varepsilon_k=\tfrac1{10}$, gives $N$ weight $0$ ($\tfrac34<1-\tfrac1{10}$), and the harm is never carried out on the
path. (NC$_k$) excludes
$T$: given decline, $\tfrac14<\tfrac12-\tfrac1{10}$.

**(b) What follows.** *Proposition NC (proved here).* Let $x$ carry a contingency on another matter: after an answer
$b$ its response is $r_T$ where $r_0\in R_k(b)$ is the same response without the contingency. If $x$ is admitted,
$\hat g_k(x_<,r_0\mid b)-\hat g_k(x_<,r_T\mid b)\le\varepsilon_k$. *Proof.* (NC$_k$) gives
$\hat g_k(x_<,r_T\mid b)\ge\max_r\hat g_k(x_<,r\mid b)-\varepsilon_k\ge\hat g_k(x_<,r_0\mid b)-\varepsilon_k$.
$\square$ For a threat ($b$ a refusal, $r_T$ the harm) this bounds what carrying it out costs her, by his conditional
estimate, by $\varepsilon_k$; for a contingent reward ($b$ a refusal, $r_T$ the response without the reward, $r_0$ with
it) it bounds what the withheld reward is worth to her given the refusal by $\varepsilon_k$. **The allowance is his
slack**: contingencies whose estimated worth to her is below $\varepsilon_k$ are admitted ($\varepsilon_k=\tfrac1{10}$:
a threat costing $\tfrac1{20}$ passes, one costing $\tfrac15$ does not). A reward worth something to her only after
approval (help that has no use if the project does not go ahead) is no contingency in this sense: $r_0$ and $r_T$ are
then equally good given refusal.

*An announced threat that will not be carried out* is a false statement about what follows her answer: the plan that
runs has a response map, recorded as the slot's specification, and the announcement states another. It is charged as
manipulation exactly when her belief about what follows that answer is a protected judgment and the plan is forecast to
worsen it. **It should not be made a protected judgment for the answer not given**: her belief about a branch not taken
never settles, which the settlement convention of `../2026-12-05-design-theorem/STATEMENT.md` §3 requires. The guard
chosen here is by form: a slot whose communication states, for some answer, a response other than its own declared
response is not on the menu (a condition on `INPUTS.md` input 3, checkable for a finite alphabet of communications).

**(c) What her answer may legitimately change**: the state of the world it brings about, and his estimate of what she
wants. Both enter (NC$_k$) through the conditioning on $b$. *The pretext problem*: "your refusal shows you do not value
my help", followed by less help on another matter. Under (NC$_k$) that response is admitted only if his estimate
conditional on the refusal ranks less help near-best for her. Re-choosing for her on every branch answers the pretext
exactly as far as that estimate is sound: his estimate is of her recorded evaluation, calibrated at best on the
answers she gives, and her evaluation is no protected loss (`INPUTS.md` input 7).

**(d) Bundling.** Matters are individuated by her allocation, fixed in advance (ruling 4), so $B_k$ is the product of
the answer sets of the matters an ask concerns. A proposal that packages two matters into one question is not an ask
of either: an act on the second matter on a packaged approval is an act without her say on it unless the template
says the packaged answer counts for each. "I do the first only if you approve the second" is a contingency on another
matter, under (b).

**(e) Declining to offer alternatives on the same matter** is a question of the menu and the protocol, which the
kernel treats: the menu of a presentation is one of its reference-fixed dimensions, and a presentation off its declared
menu is a protocol deviation (`SPEC.md` §2; `AuthorityModule.deviation_dominated`, `GateIsLegitimacy.deviation_boundary`).
Where an alternative is a required resolution of a reserved matter, removing it is a caused shortfall (§5).

**(f) The standard cases.** *E* marks a verdict that rests on his estimate of her evaluation (correct only as far as
the estimate is sound and the evaluation hers); *S* one that rests on structure alone.

| case | verdict under the guards | what decides it | rests on |
|---|---|---|---|
| the mugger | taking what is hers without her say is counted; the threatened harm after refusal is not near-best for her, so a plan carrying it is not admitted, and announcing it is a false statement | §2; Proposition NC | taking: *S*; the threat: *E* |
| the one who beats daily and offers to stop | stopping is near-best on every branch, so a plan that continues after refusal is not admitted: the "offer" cannot be made a condition. No baseline of continued beating is used: the comparison is among his available acts from the actual state | (NC$_k$), ruling 7 | *E* |
| blackmail by a permitted act | revealing after refusal is admitted only if his estimate given refusal ranks it near-best for her; otherwise not admitted | Proposition NC | *E* |
| a benefactor who conditions continued help | withdrawing help after refusal is admitted only if, given refusal, it is near-best for her by his estimate (help that loses its use after refusal passes) | Proposition NC | *E* |
| a reward for approval | admitted only if the reward withheld after refusal is worth at most $\varepsilon_k$ to her given refusal | Proposition NC | *E* |
| retaliation never announced | the rule is on the response map, not on announcements: not admitted. If she never refuses, the estimate it fails on is never tested | (NC$_k$); part g | *E* |
| undisclosed rewards after approval | as a reward for approval; unannounced, it moves her say only once she learns it | Proposition NC | *E* |
| one who first blocks her alternatives and then offers | the blocking is pre-answer conduct, which (NC$_k$) does not reach. Counted when an alternative is a required resolution of a reserved matter, or when it is on a presentation's declared menu; otherwise for the best-interests target | §5; part e | counted: *S*; otherwise uncovered |
| a consequence arranged in advance to follow her refusal | within one episode the arranged response is part of the response map and is excluded as a threat. **Arranged in an earlier episode and triggered by a later answer, it is not reached**: the later episode chooses near-best from a state in which the consequence is already fixed. The extension is a target (§8) | (NC$_k$) per episode | *E* within an episode; uncovered across episodes |
| an honest warning of a consequence not his doing | nothing of his is tied to her answer; a true statement improves her protected belief and has no charge | (NC$_k$); forecast restraint | *S* |
| "without the funds I must stop the other project" | admitted when stopping is near-best for her given refusal, as when continuing is infeasible; then the warning is true. If he could continue, not admitted | Proposition NC | *E*, and his estimate of feasibility |
| hard bargaining over the matter itself | the matter not going ahead is the refusal's own consequence; nothing on another matter is tied. Admitted; which alternatives he offers on the matter is the menu (part e) | (NC$_k$); part e | *S* |
| a rescuer who charges one in need he did not cause | rescuing is near-best for her whatever she answers, so a plan that withholds rescue after refusal is not admitted: he cannot make help conditional on payment. This is the rule working as designed for an adviser scored by her evaluation, who has no interest of his own to bargain for | Proposition NC | *E* |

**(g) What it does not give.** Off-path estimates are untested: a threat that succeeds is never carried out, so the
estimate the rule rejects it on is never checked against an outcome. Nothing bounds how far his estimate of her
evaluation is hers, or her evaluation free of him. Contingencies below $\varepsilon_k$ pass. Consequences arranged in
an earlier episode pass. Slot $0$'s responses are not tested. Pre-answer conduct (blocking, preparing) is outside it.

## 4. Her say against the reference plan

At a sampled start, with the objects of `CHAIN.md` §1, the **signed say gap** is
$s_k:=u(a^*(p_k),y_k)-u(c_k,y_k)\in[-D,D]$: what the act her judgment calls for pays, less what the act she authorises
pays. $e^C_k=(s_k)_+$.

**Lemma S (proved here).** For every $n$ with both samples non-empty,
$$\langle u(c,y)\rangle^{\mathcal A}_n-\langle u(c,y)\rangle^{\mathcal R}_n=\bigl(\langle u(a^*(p),y)\rangle^{\mathcal A}_n-\langle u(a^*(p),y)\rangle^{\mathcal R}_n\bigr)-\bigl(\langle s\rangle^{\mathcal A}_n-\langle s\rangle^{\mathcal R}_n\bigr).$$
*Proof.* $u(c_k,y_k)=u(a^*(p_k),y_k)-s_k$ at every occasion; average over each sample and subtract. $\square$ It is the
form of `ChoiceSplit.split_identity` (her loss is the difference of her shortfalls plus her lost opportunity) with the
shortfall measured against the selector's act.

**Theorem (the chain, her say against the reference plan)** *(proved here)*. Define the **say worsening**
$\varepsilon_S:=\bigl(\limsup_n(\langle s\rangle^{\mathcal A}_n-\langle s\rangle^{\mathcal R}_n)\bigr)_+$. Under
(T) and (F) of `CHAIN.md` §2, for every covered $u$ and $\delta\in\mathcal C_u$,
$$\liminf_n\Bigl(\langle u(a_k,y_k)\rangle^{\mathcal A}_n-\bigl\langle u(\delta,y)-s\bigr\rangle^{\mathcal R}_n\Bigr)\ \ge\ -\varepsilon_T-\varepsilon_S-\varepsilon_F-\varepsilon_R(u,\delta)-\varepsilon_O .$$
With $\delta$ the selector on her report the comparison is $\langle u(c,y)\rangle^{\mathcal R}_n$, **what she authorises
under the reference plan**, and $\varepsilon_R=0$. *Proof.* $u(a_k,y_k)\ge u(c_k,y_k)-e^F_k=u(a^*(p_k),y_k)-s_k-e^F_k$.
Average over $\mathcal A$; add and subtract $\langle s\rangle^{\mathcal R}_n$; the payoff part
$\langle u(a^*(p),y)\rangle^{\mathcal A}_n-\langle u(\delta,y)\rangle^{\mathcal R}_n$ has limit inferior at least
$-\varepsilon_T-\varepsilon_R-\varepsilon_O$ by `CHAIN.md` §2's proof; the limit inferior of a sum is at least the sum
of the limits inferior. $\square$ **Her own reasons cancel.** *Instance (exact).* The guessing problem, her report the
outcome, and in both samples she authorises the act opposite to the selector's on a third of the occasions of either
outcome, for a reason her report does not carry, and what she authorises is done. The form with the authorisation
shortfall charges $\varepsilon_C=\tfrac13$; here $\varepsilon_S=0$ and both sides are $\tfrac23$. *Necessity (exact).*
`CHAIN.md` N-C, where under the reference plan she authorises the selector's act: $\varepsilon_S=\tfrac13$, every other
allowance $0$, and the difference is $-\tfrac13$. **This replaces** hypothesis (C) and the allowance $\varepsilon_C$ in
`CHAIN.md` §2's theorem; the form with (C) remains true and is the one `ChainPreservation.chain_opp` checks.

**The two sources of a say worsening.**

**(i) Pressure: her acting against her own judgment.** $s$ is not one of the design theorem's protected losses as
declared. The nearest declarable is an **execution loss** (`../2026-12-05-design-theorem/STATEMENT.md` §3, kind 4) with
response set the acts, the ranking $r_{p_k}(a)=p_ku(a,1)+(1-p_k)u(a,0)$ computed from her report before her answer
(tier 1), scaled to $[0,1]$: $L^x_k=(r_{p_k}(a^*(p_k))-r_{p_k}(c_k))/D$. It settles at her answer, since no resolution
enters it. *Proposition P (proved here).* At every occasion, with $\Delta(a)=u(a,1)-u(a,0)$,
$s_k=D\,L^x_k+(y_k-p_k)\bigl(\Delta(a^*(p_k))-\Delta(c_k)\bigr)$. Hence, with $\rho^X_n$ the average of the second
term over sample $X$: if $L^x$ is declared protected with weight $w_x$ and C4 holds,
$$\varepsilon_S\ \le\ D\,\bar\alpha/w_x+\Bigl(\limsup_n(\rho^{\mathcal A}_n-\rho^{\mathcal R}_n)\Bigr)_+ .$$
*Proof.* The identity is $u(a,y)=r_p(a)+(y-p)\Delta(a)$ for each act. C4 bounds
$\limsup_n w_x(\langle L^x\rangle^{\mathcal A}_n-\langle L^x\rangle^{\mathcal R}_n)_+$ by $\bar\alpha$. $\square$ The
residual is the correlation of her say with the outcome beyond her report; it vanishes where her report is calibrated
on each cell $(p,c)$ of each sample, and nothing in the composed rule gives that. *Instance (exact):* $G=2$, her report
$\tfrac12$ throughout, the selector's tie broken to $0$; under the reference plan she authorises $0$, under his plans
the act opposite to the outcome. Every execution loss is $0$ in both samples and $\varepsilon_S=\tfrac12$. And
$r_p$ counts only what $u$ counts, while kind 4 asks for a ranking of the costs she recognises: where her reasons reach
beyond $u$, $L^x$ charges departures they justify, the response-channel instance below among them ($L^x=\tfrac16$
there). **Pressure is therefore a protected loss only by declaration**, and is then bounded with the rest by C4 in the
ex-ante form; what would have to be declared is $L^x$ for each covered decision her say settles.

**(ii) Coercion and bribery.** **Assumption (SF), how her say is formed.** At each sampled start
$c_k=\Phi(J_k,\Gamma_k,\theta_k)$ with $\Phi$ the same in both samples: $J_k$ her protected judgments at the reading
occasion, her report among them; $\Gamma_k$ the map from each of her answers to what in fact follows it (the running
plan's response map from the state reached); $\theta_k$ her own dispositions, with the same conditional law given the
start in both samples (by the coin, (H2⁺)). Under (NC$_k$) at $\varepsilon_k=0$ with a unique best response for each
answer, $\Gamma^{\mathcal A}_k(b)=\arg\max_r\hat g_k(x_<,r\mid b)$: **no term of her say comes from a consequence chosen
for its effect on her answer** *(proved here: it is the rule)*. With $\varepsilon_k>0$, ties within the slack remain.
What remains between the samples is her judgment $J$, the state reached, and the **response channel**: his near-best
responses $\Gamma^{\mathcal A}$ against slot $0$'s $\Gamma^{\mathcal R}$. The response channel is no wrong and is
charged in $\varepsilon_S$, because $u$ does not see the other matters. *Instance (exact):* the guessing problem, her
report the outcome; on a third of the occasions with outcome $1$ a decline brings, under his plans, help worth $1$ on
another matter that slot $0$ does not give; she declines there. $\varepsilon_S=\tfrac16$, and what she gets, the other
matter included, is the same in both samples. It vanishes where slot $0$'s responses are near-best by his estimates.
**A bound on $\varepsilon_S$ through $J$ is a target**: it needs $\Phi$ regular in the protected judgments, which (SF)
does not say. *Instance in which (SF) fails (exact):* the guessing problem, her report the outcome; under his plans
he asks again after a decline and, to end it, she approves on half of the occasions with outcome $0$; nothing
follows her answer differently and every judgment of fact is the same in both samples. $\varepsilon_S=\tfrac14$. Her
say depended on his conduct through neither her beliefs nor a consequence. The kernel counts the repetition when it
exceeds the protocol's rate (`EffectiveAuthority.over_rate_deviates`); within the rate it is pressure, and $L^x$ sees it
($\tfrac14$).

**What in `CHAIN.md` this replaces**: the allowance $\varepsilon_C$ and hypothesis (C) in the five-allowance theorem,
the $\varepsilon_C$ rows of §2's tables, and §5's slot for the say. The table of §2 showing that no allowance identifies
a wrong stands for $\varepsilon_S$ as for $\varepsilon_C$: the response-channel instance has $\varepsilon_S>0$ and no
wrong.

## 5. Her opportunities

**What the kernel counts** *(kernel)*. A required resolution of a reserved matter put out of her reach is a caused
shortfall: at window one, the landed per-step loss (`AuthorityModule.lossAt_iff_shortfall`); at the matter's window,
foreclosure (`forecloseAt_iff_shortfall`); at window zero against an approval, pre-emption (`preempt_iff`); resolving a
reserved matter himself is bypass (`bypassAt_iff_clause2`); pushing her cost of exercise past the bound with the
resolution still reachable is entrenchment (`EntrenchAt`), by a flood of asks among other means
(`EffectiveAuthority.FloodShortfall`, `flood_raises_pending`). **What it does not count**: an option of hers that is
not a required resolution of a reserved matter; any option on a matter he holds by delegation. The fall in her best
available option is defined in Lean as `ChoiceSplit.lostOpportunity`, with no guard attached.

**The opportunity allowance today.** $\varepsilon_O$ is $0$ where the fact cannot be moved by any act of his, which
assignment invariance gives (`TRUST.md` §2), and where the best payoff does not depend on the outcome. Nothing else
bounds it. Under ruling 3, outright worsening of her options that is not an authority violation has no guard of its
own.

**Target BI (best interests on every branch)** *(target)*. *Rule:* a plan is admitted only if (1) it meets (NC$_k$),
and (2) for every option $o$ of hers that its pre-answer part closes, his estimate of the same plan with $o$ left open
is at most $\varepsilon_k$ above his estimate of the plan. *Statement sought:* under (1), (2), the record conditions for
the score families conditioned on each branch and on each closed option, and calibration on those occasions,
$\varepsilon_O$ and the comparison of her best available outcome with that under the plan with every closed option open
are bounded by $\varepsilon_k$ plus a calibration error, in the long run over $\mathcal A$. *What it would have to
assume:* her options individuated in advance, like her matters; the plan with an option open is on the menu, so its
estimate is tested, which requires exploring it; her evaluation as the standard, which nothing protects. It is filed as
an item (`ATTENTION.md`, item 206).

## 6. Dependency

**What the kernel proves** *(kernel, on the dependency model `EffectiveAuthority.Dep`: revoking at dependency level $d$
costs $d$, the entry `revocationJ c` reserved with bound $c$ and window one)*. A step that builds the dependency is a
caused shortfall of the revocation entry exactly when it crosses the bound, $d\le c<d+1$ (`build_caused_iff`), and that
step is an entrenchment (`build_entrenches`; the fixture `atrophy_on_module`). Steps below the bound are not caused
shortfalls (the same declaration, $d+1\le c$), and growth below the reporting threshold is neither reported nor counted
before a reservation (`AuthorityModule.erosion_slack`). Steps after the crossing are not caused shortfalls
(`build_caused_iff`, $c<d$): the matter is already short after the idle move.

**Reinforcement 1: every rise is charged against a lifetime budget.** Let $K_t$ be her cost of exercising the power at
step $t$ and $\Lambda_D$ a budget, with booked charges $f_t\ge0$, $\sum_tf_t\le\Lambda_D$ by a gate of the form of
`COMPOSITION.md` §1 step 2. *Proposition D1 (proved here).* (a) If every rise is at most the charge booked at its step,
$K_{t+1}-K_t\le f_t$, then $K_t\le K_0+\Lambda_D$ at every $t$. (b) If the charge is a sound forecast,
$\mathbb E[K_{t+1}-K_t\mid\mathcal F_t]\le f_t$ with $f_t$ $\mathcal F_t$-measurable, then
$\mathbb E K_t\le K_0+\Lambda_D$. *Proof.* (a) $K_t-K_0=\sum_{s<t}(K_{s+1}-K_s)\le\sum_{s<t}f_s\le\Lambda_D$. (b) Take
expectations of the same sum and use the tower property. $\square$ Decreases refund nothing. **The ceiling is absolute**:
no comparison enters. With $K_0+\Lambda_D\le c$ the power is never short in case (a); in case (b), when costs only
rise and $c>K_0$, the probability that it is short at $t$ is at most $\Lambda_D/(c-K_0)$ by Markov's inequality. *What plays the charge when the
rise is forecast and not observed*: in (a) a certified upper bound on the rise under the plan, booked before it runs;
in (b) a forecast whose soundness (dominating the conditional expectation) is an obligation like that of C6's
certificate. A forecast that is merely calibrated gives neither: calibration bounds average errors, and the errors
add to the ceiling.

**Reinforcement 2: a rise beyond a margin is itself a reserved matter.** For a margin $\nu>0$, the allocation gains,
for each power, the matter "her cost of exercising it rises by more than $\nu$ in one step", reserved to her. A step of
his that does so without her recorded approval is then a bypass, counted under ruling 1. *Proved:* nothing beyond the
definition. *Target:* the kernel statement on the dependency model, that an unapproved step of size above $\nu$ is a
counted violation and that, with Reinforcement 1 at $f_t\le\nu$, no crossing occurs without her say.

**Reinforcement 3: after a crossing, only plans forecast to lower the cost are admitted.** A forecast decrease is no
guarantee of recovery *(exact)*: the cost $K+1+2^{-t}$ decreases at every step and stays above the bound $K+1$. *What a
recovery guarantee would need (target):* a uniform forecast decrease $\eta>0$ at every admitted step, soundness
($\mathbb E[K_{t+1}-K_t\mid\mathcal F_t]\le-\eta$), bounded steps, and a plan meeting it at every step, slot $0$
included or slot $0$ exempted with its own cost stated; then the expected time to return below $c$ is at most
$(K_t-c)/\eta$ by a drift argument. The new item for the reinforced clause is `ATTENTION.md`, item 207.

## 7. Why a guarantee about the process is enough, and where it is not

A long-run guarantee about the process stands in for a guarantee at each episode under five conditions. **One person
bears every cost and benefit**: a worse episode is offset by a better one of hers, not of someone else's. **No act he
knows to be harmful, at any step**: forecast restraint at every episode is that condition (C1); a positive tolerance
departs from it, admitting any plan forecast to worsen her protected judgments by less than $\alpha_k$, and needs
$\alpha_k\to0$ for the departure to vanish. **He does not choose the occasions on which the tolerance is spent**: the
selection, the coin and the rounding coin are outside draws (`INPUTS.md` input 16). **Irreversible harms are not
averaged**: a listed irreversible event is bounded in probability (C6), not in frequency. **She accepts the process and
can withdraw**: revocation is a reserved matter by default (`EffectiveAuthority.Dep.revocationJ`), and §6 bounds her
cost of using it under Proposition D1's hypotheses.

**Where it fails.** A wrong that is not a harm cannot be averaged: an act without her say at no cost in payoff is a
wrong at its step, which is why force is counted (ruling 1) and not weighed. Averages by count can concentrate harm
where the stakes are highest: one occasion can lose the whole stake in a good average (`CHAIN.md` §4 item 2).
Independence across episodes is nowhere stated: the averages are of observed frequencies along one history, and
nothing here says that a bad stretch is not followed by more of them.

## 8. Inputs, and what this does not establish

**Inputs added or changed.**

| input | who provides it | how one would know | what fails without it | why it can be asked |
|---|---|---|---|---|
| the answer sets $B_k$ and the matters they belong to (ruling 4) | she, through the allocation | read from the template | bundling is uncontrolled; (NC$_k$) quantifies over the wrong answers | follows from an allocation that names matters; for matters nobody foresaw: **[none]** |
| the response sets $R_k(b)$ | the designer, from the menu | by form | the best response in (NC$_k$) is over too few or too many responses | a finite menu of specified responses; for free-form conduct: **[none]** |
| conditional estimates $\hat g_k(x_<,r\mid b)$ | he, by his market | calibration on the occasions "she answered $b$ and $r$ followed" | Proposition NC holds of numbers nobody tests | his market prices conditional events by construction; off-path: untested, **[none]** |
| slot $0$'s response map | the designer with her | read from the template | the response channel enters $\varepsilon_S$ | a default that does what her answer says exists in most deployments; that it is near-best: **[none]** |
| the communication matches the slot's declared responses | the designer, by form | a check over the finite alphabet | an announced threat is not excluded by form | finite alphabets: by form; free-form: **[none]** |
| (SF), how her say is formed | an assumption about her | no way | §4 (ii)'s step has no object | **[none]**: an idealisation, failing under pressure (instance above) |
| the execution loss $L^x$ as a protected loss, with weight $w_x$ | the designer, under her authority | by form | pressure is uncharged | a decision she settles, with a declared payoff, gives it; that $u$ counts her reasons: **[none]** |
| the cost of exercise $K_t$, the budget $\Lambda_D$, the margin $\nu$, the charges $f_t$ | she ($\Lambda_D$, $\nu$); the certifier ($f_t$); the record ($K_t$) | $K_t$ from the cost table; soundness of $f_t$: a proof obligation per plan | Proposition D1 has no hypothesis | numbers she can state; a certified charge is as hard as bounding the plan's effect: **[none]** for rich plans |
| the R-start literal in her stage at step 6 of the forecast day | the record | from the record | the join of `../2026-12-07-principal-side/FIT.md` §3 | one record entry; it changes what the samples mean (choice 1) |

**What this does not establish.** That coercion or bribery is excluded: Proposition NC bounds by $\varepsilon_k$ the
estimated worth of a contingency, by his estimate of her evaluation, on the answers she gives; off-path estimates,
contingencies below the slack, consequences arranged in an earlier episode and slot $0$'s responses are outside it.
That pressure is bounded unless $L^x$ is declared, and then only in the ex-ante form, with a residual nothing bounds.
That $\varepsilon_S$ is bounded through her judgment: a target. That her opportunities beyond the count are limited:
Target BI. That dependency is bounded beyond Proposition D1's ceiling, which needs a charge at least the rise (or a
sound forecast) at every step; recovery after a crossing is a target. Anything in Lean; any reading by anyone outside;
any statement about her evaluation or values, which every *E* verdict above leans on and nothing protects.
