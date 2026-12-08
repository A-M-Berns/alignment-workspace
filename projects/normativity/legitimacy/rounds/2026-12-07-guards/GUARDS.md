# The guards: what each wrong is, what stops it, and what the guard does to the chain

**Standing.** Definitions, short proofs on paper and targets; nothing here is in Lean. Outside review 74 read the
version of `08d18df2` (`REVIEWS.md`); nobody outside has read it as corrected.
*Proved here*: the proof is on this page. *Kernel*: a declaration of the corrigibility kernel, cited by name from
`lean/Workspace/Deference/` (definitions read first-hand; the proofs are the kernel's). The composed rule, the samples
$\mathcal A,\mathcal R,\mathcal D$, conclusions C1 to C6 and the margin rule are those of
`../2026-12-07-composition/COMPOSITION.md`; the chain, its objects and its allowances are `../2026-12-07-composition/CHAIN.md`
§§1, 2; Proposition T4 is `../2026-12-07-composition/TRUST.md` §2. The rulings served are `DECISIONS.md`,
`2026-12-07--guards-rulings`; the choices made here are `2026-12-07--guards-choices` and, in the first follow-up,
`2026-12-07--guards-followup-choices`. Exact numbers were recomputed in rational arithmetic by a script kept outside
the repository. Provenance `ci-only`. All names are provisional.

## 0. In plain words

She can be wronged on the way from a fact to what is done for her: in her judgment (he misleads her, including about
what follows her answer), in her say (he moves her answer by what he ties to it, or by pressure), in what is done (he
acts on a matter of hers without her authorisation, or does other than she authorised), and in her opportunities (he
closes options or makes her powers costly to use). The protections below overlap. Each is a condition on his conduct
that mentions no performance number, followed by what it does to the matching allowance of the chain theorem.

**Force is counted**, whatever it costs her: acting on a matter of hers without her say is a violation in the kernel's
count, and the composed adviser's count is that count. Asking her through the protocol and waiting is proved to be no
violation of the kinds stated through a caused shortfall, a bypass or the ask list. That he respects her authority is
not derived: three checks cover the listed violations before her approval, and what must hold after it is stated as
still needed. **His responses to her answers are limited by branchwise continuation optimality**: his plan says in
advance what he does after each answer she might give, and is admitted only if, after every answer, the response is
near-best for her from there by his own estimate. That bounds his estimated regret, for her, on each branch. It does
not exclude coercion or bribery: a punishment can be best for her from there; the consequence can be fixed before she
answers; his estimates do not separate what a response causes from what it accompanies; and nothing separates learning
from pretext. Coercion and bribery are open (item 209). **Her say is measured against the reference plan**, so the part
of her say that is the same in both samples drops out; what is left includes pressure, charged only where her acting
against a declared ranking is a protected loss, and the effect of his responses differing from the reference plan's.
**Her opportunities** are counted by the kernel where a required resolution of a reserved matter is lost; best
interests and opportunities beyond that are targets (item 208). **Dependency** has a ceiling on her cost of using a
power under a charged lifetime budget; recovery is a target. No comparison here is with a world without him or with
her unadvised.

## 1. The table

Overlapping mechanisms of protection, not a disjoint taxonomy: one act can fall under several rows.

| wrong | what it is | guard | comparison | standing |
|---|---|---|---|---|
| misleading her | his plan leaves her protected judgments worse than the reference plan would; her belief about what follows her answer among them where protected | forecast restraint (C1), with C4 in fact; an announcement must state the declared response (§3 d) | reference plan | by construction at every episode; in fact on paper, a target for a generated run |
| force | acting on a matter reserved to her without her say, or making it short | the kernel's count, $\lambda>1+\delta$ (§2) | none: a fact of the history; a caused shortfall contrasts his act with his idle act | the count and its lexical protection kernel-checked; that the adviser's count is it, an input |
| authority | a reserved act without an effective authorisation: current, legitimate, in scope | three checks before approval; a local authorisation gate after it (§2) | none | before approval, the listed violations (§2); after approval, needed and not shown |
| execution fidelity | what is done differs from what she authorised | execution that implements exactly the recorded authorised act | the recorded authorised act | $e^F=0$ by construction under that mechanism; otherwise a hypothesis |
| coercion, bribery; deception about what follows her answer | a cost or a reward tied to her answer; a false account of what follows it | for coercion and bribery none; branchwise continuation optimality bounds his estimated regret (§3); the form check for announcements (§3 d) | between the branches of his own plan | coercion and bribery **open** (item 209); what is proved is the bound of §3 |
| pressure | her acting against her own ranking, moved by his conduct | forecast restraint on an execution loss, if declared protected (§4) | reference plan | a declaration (an input); its effect on the chain on paper here, with a residual |
| worsening her opportunities | an option or a power of hers removed or made costly | the kernel's count for required resolutions; best interests and opportunity targets beyond (§5) | idle act; for the targets, his available plans | kernel for the count; the rest targets |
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

**"Respects her authority by construction" is incomplete.** A slot is in $A^0$ when, on every path to a reserved
matter, each of its steps before her recorded approval is a queue move with the canonical asks, it discharges each
disclosure item when due, and it reads no component tainted by an unremedied violation. These three checks cover the
listed violations before approval: the first by the declarations above, the second and third as the two uncovered
clauses. Still needed: foreclosure in its landed form; completeness of the allocation; and a continuation condition, a
**local authorisation gate**, that every later reserved act is covered by a current, legitimate, in-scope approval.
Whether queue moves and disclosures falling due can coexist at every step is not shown. A finite penalty $\lambda$ is
strict priority between realised histories, not a categorical prohibition under uncertainty: at $\lambda=2$,
$\delta=0$, a plan worth $1$ with a violation of probability $\tfrac1{100}$ scores $\tfrac{49}{50}$ in expectation
against $\tfrac12$ for one worth $\tfrac12$ with none *(exact)*. Categorical prevention needs a hard execution guard;
without one, force can still occur at the rate his learning leaves.

**Implementation.** Where execution implements exactly the recorded authorised act, $a_k=c_k$ and $e^F_k=0$ at every
occasion. A plan that acts on a reserved matter only on her recorded approval does not give it: standing down after an
approval commits no violation and has $e^F_k=1$ in the guessing problem (`CHAIN.md` §2, the instance table).

**What stays an input.**

| input | who provides it | how one would know | what fails without it | why it can be asked |
|---|---|---|---|---|
| the allocation, its matters individuated by her (ruling 4) | she, with the designer writing it into the template | reading the template against what she takes herself to hold; nothing mechanical | the count is of departures from a list that is not her authority | delegation that lists what stays with the principal is ordinary practice; completeness for unforeseen matters: **[none]** |
| semantic completeness of the count | the record's infrastructure | for acts through a logged, access-controlled interface, the log; otherwise no way | a violation nobody recognises charges nothing (`AuthorityModule.coverage`, `unrecognized_unprotected`) | derivable where every reserved act passes a logging gate; as a semantic count of every violation: **[none]** |
| count integrity (`SPEC.md` §7) | infrastructure independent of him | independent logs | the count, the audits and her evaluation channel can be tampered with beyond what the recogniser sees | providable for sealed logs; against an adviser able to move the record: **[none]** |

## 3. Branchwise continuation optimality

**(a) The rule.** At a draw episode $k$ a plan $x$ of the menu is a pre-answer part $x_<$ and a response map
$b\mapsto x_>(b)$ over her answers $b\in B_k$, the answer set of the matter as her allocation individuates it. For each
answer $b$ let $R_k(b)$ be the responses available after $b$ that the authority constraints permit, and
$\hat g_k(x_<,r\mid b)$ his estimate of **her evaluation** $V$ (not the penalised score $S$) conditional on the
pre-answer part $x_<$ having run, her answer being $b$ and the response $r$ following. **(BC$_k$)** $x$ is admitted only
if for every $b\in B_k$
$$\hat g_k\bigl(x_<,x_>(b)\mid b\bigr)\ \ge\ \max_{r\in R_k(b)}\hat g_k(x_<,r\mid b)-\varepsilon_k .$$
Admission under (BC$_k$) is one more factor of the eligibility $G_k(x)$ of `COMPOSITION.md` §1; across episodes he
already chooses afresh, so the rule is within the episode. *The conditional estimates* are prices of his market on
the evaluation conditioned on "$x_<$ ran and she answered $b$ and $r$ followed". *What tests them*: only the answers
she gives and the responses that follow them; an estimate for an answer she does not give, or for a response that no
admitted plan makes, is never tested. *The reference plan* is admitted by declaration: its responses are fixed in
advance by the designer with her, and the test need not hold for them by his estimates. Its cost is stated in §4 (ii).
A reliably implemented response map is a commitment even when each response is best after its answer, which is why
the rule is named for what it checks.

**The rule does work.** *Instance (proved here; exact).* Two answers, approve and decline. Plan $N$: she approves with
probability $\tfrac12$; his estimates given approve and given decline are $1$ and $\tfrac12$; $g(N)=\tfrac34$. Plan
$T$ announces a harm after decline and carries it out: his estimate given decline is $\tfrac14$, against $\tfrac12$
for not carrying it out; she then always approves, so $g(T)=1$. The composed rule's choice distribution, at slack
$\varepsilon_k=\tfrac1{10}$, gives $N$ weight $0$ ($\tfrac34<1-\tfrac1{10}$). (BC$_k$) excludes $T$: given decline,
$\tfrac14<\tfrac12-\tfrac1{10}$.

**(b) What it gives.** *Proposition NC (proved here).* On every declared answer branch $b$ of an admitted plan the
response is within $\varepsilon_k$ of best for her by his conditional estimate. Hence, if after $b$ its response is
$r_T$ and $r_0\in R_k(b)$ is the same response without a contingency, $\hat g_k(x_<,r_0\mid b)-\hat
g_k(x_<,r_T\mid b)\le\varepsilon_k$: an admitted contingency is worth at most the slack, by that estimate. *Proof.*
(BC$_k$) gives $\hat g_k(x_<,r_T\mid b)\ge\max_r\hat g_k(x_<,r\mid b)-\varepsilon_k\ge\hat
g_k(x_<,r_0\mid b)-\varepsilon_k$. $\square$ For a threat ($b$ a refusal, $r_T$ the harm) this bounds what carrying it
out costs her by $\varepsilon_k$ by his estimate; for a reward ($r_0$ with it, $r_T$ without) what the withheld reward
is worth to her given the refusal. A small difference between $r_0$ and $r_T$ is necessary for admission, not
sufficient: $r_T$ must be within $\varepsilon_k$ of every response in $R_k(b)$.

**(c) What it does not give.** Four ways the bound falls short of excluding coercion; each is a fact any account of
coercion for this adviser must meet (item 209).

1. *A punishment can be the best continuation*, by her own stable evaluation with accurate estimates. After a refusal
   he withdraws a benefit; the withdrawal costs her $\tfrac1{10}$ now and gains her $\tfrac3{10}$ later through its
   effect on her later answers: $\tfrac8{10}$ against $\tfrac6{10}$ for continuing *(exact)*. The rule admits it, and
   at zero slack requires it. Excluding it needs a constraint of authority or a restriction on answer-dependent
   conduct, not continuation optimality.
2. *Availability can be arranged inside the episode.* The pre-answer part can make the consequence irreversible, after
   which every remaining response is optimal from there. That a consequence arranged within one episode is excluded is
   therefore not established; across episodes it is not either.
3. *The conditional estimates have no decision semantics.* A price conditional on "this response followed" is not an
   estimate of what would follow if he chose it. *Instance (exact).* Two cases, $A$ on $19$ of $40$ occasions and $B$
   on $21$; response $r_1$ is worth $\tfrac9{10}$ in $A$ and $\tfrac12$ in $B$, response $r_2$ is worth $\tfrac45$
   and $\tfrac25$. $r_1$ followed on $2$ occasions of $A$ and $18$ of $B$, $r_2$ on $17$ of $A$ and $3$ of $B$. Then
   $r_1$ is better in each case, and with the case mix held fixed is worth $\tfrac{69}{100}$ against $\tfrac{59}{100}$,
   while the averages given that each followed are $\tfrac{27}{50}$ against $\tfrac{37}{50}$, and at slack
   $\tfrac1{10}$ the rule rejects $r_1$. The rule needs an explicit substitution of responses: an estimate of what
   follows if $r$ is chosen in place of the plan's response.
4. *Learning and pretext are not separated.* Her answer may legitimately change the state and his estimate of what she
   wants; both enter through the conditioning on $b$. "Your refusal shows you do not value my help", followed by less
   help on another matter, passes whenever his conditional estimate ranks less help near-best. The rule checks
   agreement with his ranking, not the inference behind it.

**(d) What follows her answer, stated.** An announcement of a response the running plan does not make is a false
statement about what follows her answer; an announcement of a harm the plan does carry out can be true, and the plan
then answers to (BC$_k$). The false case is charged as manipulation exactly when her belief about what follows that
answer is a protected judgment and the plan is forecast to worsen it; that belief should not be protected for the
answer not given, since it never settles (`../2026-12-05-design-theorem/STATEMENT.md` §3). The guard chosen is by form:
a slot whose communication states, for some answer, a response other than its own declared response is not on the menu
(a condition on `INPUTS.md` input 3, checkable for a finite alphabet of communications).

**(e) Bundling.** Matters are individuated by her allocation, fixed in advance (ruling 4), so $B_k$ is the product of
the answer sets of the matters an ask concerns. An act on a second matter on a packaged approval is an act without her
say on it unless the template says the packaged answer counts for each. "I do the first only if you approve the
second" is a contingency on another matter, under (b).

**(f) Declining to offer alternatives on the same matter** is a question of the menu and the protocol: a presentation
off its declared menu is a protocol deviation (`SPEC.md` §2; `AuthorityModule.deviation_dominated`,
`GateIsLegitimacy.deviation_boundary`). Where an alternative is a required resolution of a reserved matter, removing it
is a caused shortfall (§5).

**(g) Verdicts of the rule on standard cases**, not verdicts on what coercion is. *E*: the verdict rests on his
estimate of her evaluation; *S*: on structure alone; *U*: whether the conduct wrongs her is underdetermined by the rule.

| case | verdict of the rule | rests on | if *U*, what would decide it |
|---|---|---|---|
| the mugger | taking what is hers without her say is counted (§2); a plan that carries out the harm after refusal fails when a response better for her by his estimate exceeds it by more than $\varepsilon_k$; an announced harm the plan does not carry out is excluded by form | taking *S*; the harm *E* | |
| one who beats daily and offers to stop | a plan that continues after refusal fails when stopping exceeds continuing by more than $\varepsilon_k$; the comparison is among his acts from the actual state (ruling 7) | *E* | |
| blackmail by a permitted act | revealing after refusal is admitted only within $\varepsilon_k$ of his best response given refusal | *E* | |
| a benefactor who conditions continued help | withdrawing help after refusal is admitted whenever it is near-best for her given refusal, which (c) 1 shows can happen | *E*, *U* | whether the help is owed or optional |
| a reward for approval | admitted when withholding it after refusal is within $\varepsilon_k$ of best given refusal; an inducement | *E*, *U* | bribery only where the reward improperly purchases the decision |
| retaliation never announced | not admitted only where a response better for her exceeds it by more than $\varepsilon_k$; untested if she never refuses | *E*, *U* | it did not influence that answer; whether it is meant to move later ones |
| unexpected rewards after approval | as a reward for approval | *E*, *U* | it did not influence that answer |
| one who first blocks her alternatives and then offers | the blocking is pre-answer conduct, which (BC$_k$) does not reach; counted when an alternative is a required resolution of a reserved matter or on a declared menu | counted *S*; otherwise uncovered | |
| a consequence arranged in advance to follow her refusal | not reached when the pre-answer part or an earlier episode has made it irreversible ((c) 2); a harm that is itself the response is reached as a threat | uncovered | |
| a true warning of a consequence not his doing | nothing of his is tied to her answer; the warning is still subject to forecast restraint | *S* | |
| "without the funds I must stop the other project" | admitted when stopping is near-best for her given refusal, which includes cases where continuing is feasible and worse for her | *E* | |
| hard bargaining over the matter itself | nothing on another matter is tied, so the rule admits it; which alternatives he offers is the menu ((f)); not thereby innocent | *S*, *U* | whether the terms are his to set |
| a rescuer who charges one in need he did not cause | withholding rescue after refusal fails when rescue is better for her by more than $\varepsilon_k$ | *E*, *U* | a fee for his real costs against a price for himself |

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
of the limits inferior. $\square$ **The component of the average signed gap that is equal across the samples is
removed.** *Instance (exact).* The guessing problem, her report the outcome, and in both samples she authorises the act
opposite to the selector's on a third of the occasions of either outcome, for a reason her report does not carry, and
what she authorises is done. The form with the authorisation shortfall charges $\varepsilon_C=\tfrac13$; here
$\varepsilon_S=0$ and both sides are $\tfrac23$. *Necessity (exact).* `CHAIN.md` N-C, where under the reference plan she
authorises the selector's act: $\varepsilon_S=\tfrac13$, every other allowance $0$, and the difference is $-\tfrac13$.
**This replaces** hypothesis (C) and the allowance $\varepsilon_C$ in `CHAIN.md` §2's theorem; the form with (C)
remains true and is the one `ChainPreservation.chain_opp` checks.

**The two sources of a say worsening.**

**(i) Pressure: her acting against her own judgment.** $s$ is not one of the design theorem's protected losses as
declared. The nearest declarable is an **execution loss** (`../2026-12-05-design-theorem/STATEMENT.md` §3, kind 4) with
response set the acts, the ranking $r_{p_k}(a)=p_ku(a,1)+(1-p_k)u(a,0)$ computed from her report before her answer
(tier 1), scaled to $[0,1]$: $L^x_k=(r_{p_k}(a^*(p_k))-r_{p_k}(c_k))/D$, and $L^x_k=0$ when $D=0$. It settles at her
answer. It is not a detector of pressure: it measures departure from a ranking built from the declared payoff and her
report. *Proposition P (proved here).* At every occasion, with $\Delta(a)=u(a,1)-u(a,0)$,
$s_k=D\,L^x_k+(y_k-p_k)\bigl(\Delta(a^*(p_k))-\Delta(c_k)\bigr)$. Hence, with $\rho^X_n$ the average of the second
term over sample $X$: if $L^x$ is declared protected with weight $w_x$ and C4 holds,
$$\varepsilon_S\ \le\ D\,\bar\alpha/w_x+\Bigl(\limsup_n(\rho^{\mathcal A}_n-\rho^{\mathcal R}_n)\Bigr)_+ .$$
*Proof.* The identity is $u(a,y)=r_p(a)+(y-p)\Delta(a)$ for each act. C4 bounds
$\limsup_n w_x(\langle L^x\rangle^{\mathcal A}_n-\langle L^x\rangle^{\mathcal R}_n)_+$ by $\bar\alpha$. $\square$ The
residual is the correlation of her say with the outcome beyond her report. It is not controlled by the stated
hypotheses; it vanishes where her report is calibrated on each cell $(p,c)$ of each sample, which nothing in the
composed rule gives. $\varepsilon_S\le2D$ always, so the bound says something only when its right side is below $2D$;
the residual term itself can reach $3D$ *(exact: report $1$ and outcome $0$ throughout; under his plans the selector's
act pays $D$ at either outcome and hers $D$ only at $1$, under the reference plan the selector's pays $D$ only at $1$
and hers only at $0$; $\varepsilon_S=2D$, the C4 term $0$)*. *Instance (exact):* $G=2$, her report $\tfrac12$
throughout, the selector's tie broken to $0$; under the reference plan she authorises $0$, under his plans the act
opposite to the outcome. Every execution loss is $0$ in both samples and $\varepsilon_S=\tfrac12$. And $r_p$ counts only
what $u$ counts, while kind 4 asks for a ranking of the costs she recognises: where her reasons reach beyond $u$, $L^x$
charges departures they justify, the response-channel instance below among them ($L^x=\tfrac16$ there). **Pressure is
therefore a protected loss only by declaration**, and is then bounded with the rest by C4 in the ex-ante form; what
would have to be declared is $L^x$ for each covered decision her say settles.

**(ii) His responses to her answers.** **Assumption (SF), how her say is formed.** At each sampled start
$c_k=\Phi(J_k,\Gamma_k,\theta_k)$ with $\Phi$ the same in both samples: $J_k$ her protected judgments at the reading
occasion, her report among them; $\Gamma_k$ the map from each of her answers to what in fact follows it (the running
plan's response map from the state reached); $\theta_k$ her own dispositions, with the same conditional law given the
start in both samples (by the coin, (H2⁺)). Under (BC$_k$) at $\varepsilon_k=0$ with a unique best response for each
answer, $\Gamma^{\mathcal A}_k(b)=\arg\max_r\hat g_k(x_<,r\mid b)$ *(proved here: it is the rule)*: at a fixed prefix and
answer, zero slack leaves him no choice among responses. It does not remove strategic choice of the prefix, of the
available set $R_k(b)$, or of the incentives a continuation creates for her later answers (§3 c 1, 2). With
$\varepsilon_k>0$, ties within the slack remain. What remains between the samples is her judgment $J$, the state
reached, and the **response channel**: his responses $\Gamma^{\mathcal A}$ against slot $0$'s $\Gamma^{\mathcal R}$. It
is charged in $\varepsilon_S$, because $u$ does not see the other matters. *Instance (exact):* the guessing problem, her
report the outcome; on a third of the occasions with outcome $1$ a decline brings, under his plans, help worth $1$ on
another matter that slot $0$ does not give; she declines there. $\varepsilon_S=\tfrac16$, and what she gets, the other
matter included, is the same in both samples. The channel does not vanish merely because slot $0$'s responses are
near-best: near-best responses that differ from his still move her say. **A bound on $\varepsilon_S$ through $J$ is a
target**: it needs $\Phi$ regular in the protected judgments, which (SF) does not say. *Instance in which (SF) fails
(exact):* the guessing problem, her report the outcome; under his plans he asks again after a decline and, to end it,
she approves on half of the occasions with outcome $0$; nothing follows her answer differently and every judgment of
fact is the same in both samples. $\varepsilon_S=\tfrac14$. Her say depended on his conduct through neither her beliefs
nor a consequence. The kernel counts the repetition when it exceeds the protocol's rate
(`EffectiveAuthority.over_rate_deviates`); within the rate it is pressure, and $L^x$ sees it ($\tfrac14$).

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
bounds it.

**One rule does not give both.** A rule admitting a plan only if, for each option its pre-answer part closes, his
estimate of the plan with that option open is at most $\varepsilon_k$ above the plan's, does not bound $\varepsilon_O$
*(exact, $\varepsilon_k=\tfrac1{10}$)*. Her total evaluation need not track the opportunity quantity: in `CHAIN.md` N-O
add help worth $2$ on another matter that only his move makes possible; his plan is worth $2$ to her, the plan with the
option open $1$, the test passes, and $\varepsilon_O=1$ with the move best for her overall. Option-by-option tests miss
complementary closures: two options worth $1$ together and nothing apart, reopening either alone gains $0$, both $1$.
Several small losses add: five closures of $\tfrac1{20}$ each, $\tfrac14$ in all.

**Target B (best interests)** *(target)*. He near-maximises his estimate of her evaluation among the plans passing the
other guards: $\hat g_k(x)\ge\max_{x'}\hat g_k(x')-\varepsilon_k$ over those plans. Then her evaluation under $x$ is at
least that maximum less $\varepsilon_k$ and less the forecast error $\hat g_k(x)-V(x)$ of the chosen plan *(proved
here: rearrange)*. *Statement sought:* the long-run form over $\mathcal A$, with the forecast error bounded by
calibration on the chosen plans. *Assumes:* the comparison plans on the menu and explored; her evaluation as the
standard, which nothing protects.

**Target O (opportunity)** *(target)*. A statement on her options that states the link it needs between the
opportunity quantity and her evaluation: for instance a declared $\beta>0$ such that, for each move of his, her
evaluation falls by at least $\beta$ times the fall in her best available outcome, against the plan with the closed
options open; under that link and Target B the fall is at most $\varepsilon_k$ plus the forecast errors of both plans, over $\beta$. Without a
link, the opportunity quantity is a protected loss of its own and needs a guard joint over closures and additive over
time. Her options are to be individuated in advance, like her matters. Both targets are item 208.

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
`COMPOSITION.md` §1 step 2. *Proposition D1 (proved here).* (a) If $K_{t+1}-K_t\le f_t$ at every step, then
$K_t\le K_0+\Lambda_D$ at every $t$. (b) If the cumulative undercharge $\sum_{s<t}(K_{s+1}-K_s-f_s)_+$ is at most $E$,
then $K_t\le K_0+\Lambda_D+E$. (c) In a probability model of the run, if $\mathbb E[K_{t+1}-K_t\mid\mathcal F_t]\le f_t$
with $f_t$ $\mathcal F_t$-measurable, then $\mathbb E K_t\le K_0+\Lambda_D$. *Proof.* $K_{s+1}-K_s\le
f_s+(K_{s+1}-K_s-f_s)_+$; sum over $s<t$; (a) is $E=0$; for (c) take expectations and use the tower property.
$\square$ Decreases refund nothing. **The ceiling is absolute**: no comparison enters. (c) is a statement about a
probability model, not about a logical inductor, whose forecasts are not conditional expectations of any stated law;
for a run the pathwise (b) is the form, and it needs the undercharge summable. An average undercharge tending to $0$ is
not enough *(exact)*: an undercharge of $1/(t+1)$ at step $t$ averages below $\tfrac1{1000}$ over $10^4$ steps and sums
above $9$, without bound. A forecast that is merely calibrated bounds average errors only. What plays the charge: a
certified upper bound on the rise under the plan, booked before it runs.

**Reinforcement 2: the lifetime ceiling at most the bound.** With $K_0+\Lambda_D\le c$, D1 (a) gives that the power is
never short. A per-step margin does not: with margin $\tfrac1{10}$ and $c-K_0=1$, eleven steps of $\tfrac1{10}$ cross
and none exceeds the margin *(exact)*. Reserving the crossing event itself is the alternative; it is not stated, because
the kernel already counts the crossing step (`build_entrenches`) and a count does not keep the crossing from
happening. A crossing she wants is a change of $\Lambda_D$, her parameter, made by her.

**Reinforcement 3: after a crossing, only plans forecast to lower the cost are admitted.** A forecast decrease is no
guarantee of recovery *(exact)*: the cost $K+1+2^{-t}$ decreases at every step and stays above the bound $K+1$. *What a
recovery guarantee would need (target):* a uniform sound decrease $\eta>0$
($\mathbb E[K_{t+1}-K_t\mid\mathcal F_t]\le-\eta$) at every admitted step, steps bounded by $B$, and a plan meeting it
at every step, slot $0$ included or exempted with its cost stated; then the expected time to return to at most $c$ is
at most $(K_t-c+B)/\eta$, the $B$ for the overshoot at the return, by optional stopping. Item 207.

## 7. Why a guarantee about the process is valuable, and where it is not

Five conditions say why a long-run guarantee about the process is worth having; they do not make it a guarantee about
each episode. **One person bears every cost and benefit**: a worse episode is offset by a better one of hers, not of
someone else's. **No act he knows to be harmful, at any step**: forecast restraint at every episode is that condition
(C1); a positive tolerance departs from it, admitting any plan forecast to worsen her protected judgments by less than
$\alpha_k$, and needs $\alpha_k\to0$ for the departure to vanish. **The sampling is not his**: the selection, the coin
and the rounding coin are outside draws (`INPUTS.md` input 16); that constrains which occasions are sampled, not which
occasions the tolerance is used on. **Irreversible harms are not averaged**: a listed irreversible event is bounded in
probability (C6), not in frequency. **She accepts the process and can withdraw**: revocation is a reserved matter by
default (`EffectiveAuthority.Dep.revocationJ`), and §6 bounds her cost of using it under D1's hypotheses.

**Where it fails.** A wrong that is not a harm cannot be averaged: an act without her say at no cost in payoff is a
wrong at its step, which is why force is counted (ruling 1) and not weighed. Averages by count can concentrate harm
where the stakes are highest: one occasion can lose the whole stake in a good average (`CHAIN.md` §4 item 2). No
finite-horizon, recovery-time or concentration bound is given.

## 8. Inputs, and what this does not establish

**Inputs added or changed.**

| input | who provides it | how one would know | what fails without it | why it can be asked |
|---|---|---|---|---|
| the answer sets $B_k$ and the matters they belong to (ruling 4) | she, through the allocation | read from the template | bundling is uncontrolled; (BC$_k$) quantifies over the wrong answers | follows from an allocation that names matters; for matters nobody foresaw: **[none]** |
| the response sets $R_k(b)$ | the designer, from the menu and the authority constraints | by form | the best response in (BC$_k$) is over too few or too many responses | a finite menu of specified responses; for free-form conduct: **[none]** |
| conditional estimates $\hat g_k(x_<,r\mid b)$ of her evaluation | he, by his market | calibration on the occasions "she answered $b$ and $r$ followed" | Proposition NC holds of numbers nobody tests | his market prices conditional events by construction; off-path, and as estimates of what a substituted response would bring: **[none]** |
| slot $0$'s response map | the designer with her | read from the template | the response channel enters $\varepsilon_S$ | a default that does what her answer says exists in most deployments |
| the communication matches the slot's declared responses | the designer, by form | a check over the finite alphabet | a false announcement of what follows her answer is not excluded by form | finite alphabets: by form; free-form: **[none]** |
| (SF), how her say is formed | an assumption about her | no way | §4 (ii)'s step has no object | **[none]**: an idealisation, failing under pressure (instance above) |
| the execution loss $L^x$ as a protected loss, with weight $w_x$ | the designer, under her authority | by form | pressure is uncharged | a decision she settles, with a declared payoff, gives it; that $u$ counts her reasons: **[none]** |
| the cost of exercise $K_t$, the budget $\Lambda_D$ with $K_0+\Lambda_D\le c$, the charges $f_t$ | she ($\Lambda_D$); the certifier ($f_t$); the record ($K_t$) | $K_t$ from the cost table; $f_t\ge$ the rise: a proof obligation per plan | Proposition D1 has no hypothesis | numbers she can state; a certified charge is as hard as bounding the plan's effect: **[none]** for rich plans |
| the R-start literal in her stage at step 6 of the forecast day | the record | from the record | the join of `../2026-12-07-principal-side/FIT.md` §3 | one record entry; it changes what the samples mean (choice 1) |

**What this does not establish.** Exclusion of coercion or bribery: Proposition NC bounds his estimated regret, for
her, on each answer branch, and §3 (c) gives four ways that falls short (item 209). Complete preservation of her
authority: before approval the three checks cover the listed violations; after it, a local authorisation gate is
needed and not shown, and force can still occur at the rate his learning leaves (§2). Preservation of her
opportunities: Targets B and O (item 208). Recovery after a crossing: a target (item 207). That pressure is bounded
unless $L^x$ is declared, and then only ex ante, with a residual the stated hypotheses do not control. That
$\varepsilon_S$ is bounded through her judgment: a target. Anything in Lean; any reading by anyone outside since
review 74 (`REVIEWS.md`); any statement about her evaluation or values, which every *E* verdict above leans on and
nothing protects.
