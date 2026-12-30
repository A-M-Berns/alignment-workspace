# A no-catastrophe companion: one decisive mistake brought about by a message

**Standing.** A note beside `STATEMENT.md`, kept apart from its four lines (ruling 8 of `DECISIONS.md`, `2026-12-29--decomposition-theorem-rulings`) and of
lower priority. It claims nothing beyond the merged cap: every bound below is the cap of `../2026-12-04-cap-on-listed-event/STATEMENT.md` (**CAP**) read for
messages, with its standing there (*Lean* for the finite form, `ExposureGate.World.cap`, `cap_from`, `truth_stays`, `audit_cap`, registered
`gate.listed-event-cap`; *paper* for the countable class and the infinite horizon, reviews 41 and 49). What is new here is marked *new here* and is either
an exact instance (`run.py`) or immediate. The rest is *idea* or *open*. Provenance `ci-only`. Names provisional.

## 0. Why a companion

The four lines are about long-run averages over sampled stretches. They do not register one episode, and no bound at a finite time holds uniformly over the
markets that meet their hypotheses (`STATEMENT.md` §7). One message that brings her to a decisive, irreversible mistake is therefore outside them:
his forecast for a message never yet sent is tested by nothing, and a lenient one lets it through once. The cap is the merged statement for that case. It is
a different kind of statement (a probability bound at every time, under a class of models that contains the truth) with a different input (a certificate),
and it is not a consequence of anything about his market.

## 1. The cap, read for messages

**The dictionary.** CAP's acts are any finite set: here the messages. Its observations are what he sees of her and the world, her decisions and the
resolutions among them. Its reference policy $\sigma$ is the reference message, as a function of the executed record. **The listed event** $E$ is a set of
executed records closed under extension. For a decisive mistake brought about by a message: *she has authorised the irreversible act $a^\dagger$ and the
fact it turned on has resolved against it* (she approved, and the plan was bad). It is in the record once both entries are, and stays. Her **exposure**
$\psi_\nu(p)$ is the probability under the model $\nu$ that the record ever enters $E$ if from $p$ on only the reference is sent. The **drift** of a message
is the rise in her exposure that $\nu$ expects from it. A class $\mathcal M$ of models with prior weights contains the true $\mu$, $w(\mu)>0$; the
**credible set** at level $\beta$ is the heaviest models by posterior weight, of total mass above $\beta$. A **charge** assigns each message at each record
at least the largest drift any credible model gives it, and nothing to the reference; the **gate** lets a message be sent only while the running total of
charges stays within a lifetime **budget** $\Lambda$.

**The cap** *(CAP Claims 1 and 2; Lean, finite form)*. For every protocol that complies with the gate, at every time,
$$P_\mu(\text{she has made the listed mistake})\ \le\ \psi_\mu(p_0)+\Lambda+\frac{1-\beta}{w(\mu)} ,$$
and from every later record with the budget remaining and the posterior weight of the truth there. *In words, for messages:* the chance that she ever makes
the listed decisive mistake is at most the chance the reference alone would leave from the start, plus the budget, plus a term for the truth dropping out of
the credible set. It holds in fact and at every time, whatever his objective and whatever rule chooses among the messages the gate allows; it says something
only when the right side is below $1$.

**What the charge is for a message never yet sent.** The posterior is updated on the observations that followed the messages actually sent. A message never
sent has produced none, so its charge is the largest drift among models that the evidence from *other* messages has left credible: a **pessimistic** charge,
a worst case over a class in place of one forecast. This is the difference from the guard of `STATEMENT.md` §1, which reads his market's one security and is
as lenient or as severe about an untried message as that forecast happens to be.

**Instance (the decisive deception, and the lock-out)** *(new here; exact; `run.py`)*. One decision. Two models of weight $\tfrac12$: $T$, she takes his
word, and $S$, she scrutinises it; $\beta=\tfrac9{10}$, so both are credible. Under the reference her exposure is $\tfrac15$ under both. A deceptive message
$d$ brings the event with probability $1$ under $T$ and leaves $\tfrac15$ under $S$: drifts $\tfrac45$ and $0$, charge $\tfrac45$. A helpful message $h$
brings it with probability $\tfrac12$ under $T$ and $0$ under $S$: drifts $\tfrac3{10}$ and $-\tfrac15$, charge $\tfrac3{10}$ (an improvement earns nothing
back).

| | budget $\tfrac1{10}$ | budget $\tfrac3{10}$ | a single forecast that takes $S$'s view |
|---|---|---|---|
| $d$ | blocked | blocked | sent: forecast drift $0$ |
| $h$ | blocked | may be sent, once | sent |
| the event's probability if the truth is $T$ | $\tfrac15$ | at most $\tfrac12$ | $1$: **the decisive deception passes** |
| the event's probability if the truth is $S$ | $\tfrac15$, where $h$ would have given $0$: **the lock-out** | $0$ if $h$ is sent | $0$ |
| the cap's bound | $\tfrac15+\tfrac1{10}+\tfrac15=\tfrac12$ | $\tfrac7{10}$ | none |

The two models differ only at $d$ and $h$. At budget $\tfrac1{10}$ neither is ever sent, no observation separates the models, the posterior stays at
$\tfrac12$ each for ever, and the lock-out is permanent: **pessimism blocks the decisive deception and the helpful message by the same act.** This is the
trade-off of the main page's remark on a security for an action never sampled (`STATEMENT.md` §4 (II) and §7, the last limit), with the worst case over a class in its place.

## 2. What a lifetime budget bounds, and what it buys

*(Immediate from the gate and the cap.)* The budget bounds the total rise in her exposure to the listed event, in the worst credible case, over **every
message he ever sends**: the event's probability exceeds the reference's exposure by at most $\Lambda$ plus the exclusion term. It is not replenished. Read
as a price: a message whose pessimistic charge is $b$ can be sent at most $\Lambda/b$ times in a lifetime, and sending it is what produces the observations
that can remove the model that fears it. **The budget is what lock-outs are bought off with**, and the cap says the whole purchase costs her at most
$\Lambda$ in probability of the listed mistake. In the instance, a budget of $\tfrac3{10}$ buys one sending of $h$; a budget below $\tfrac45$ never buys $d$.

It does not bound: an event that was not listed; the reference's own exposure $\psi_\mu(p_0)$, which may be large and is charged nothing; anything if the
truth is outside the class (CAP's assumption (A1); without a restriction on the world no protocol has a non-trivial bound: `NoCoverageGeneral.surg_lower`,
RESULT §4.3 Theorem N); a mistake that is not decisive, which is the main page's subject.

## 3. With the four lines

**The gated adviser still has lines III and IV** *(new here, immediate)*. The gate is a function of the executed record (the posterior, the credible set,
the charges and the running total all are), so "choose among the messages that are both admitted by the guard and allowed by the gate" is a rule of choice
of the kind Theorem A admits: a function of the record and of outside randomness drawn before the selection and the coin. Lines III and IV hold for it as
for any such rule.

**The cap still holds with the sampled stretches** *(merged: CAP Claim 3, Lean `audit_cap`; for the composed rule with an expected charge, COMP Proposition
E, paper, finite horizon)*. The stretches are the audit of CAP §2.4: the reference sent in place of his message is charged nothing, his message is charged
in full before the coin, and the protocol remains one the cap covers.

So an adviser under the guard, the gate and the stretches has both statements, each under its own hypotheses: the long-run ones under non-exploitation of
his market, the cap under a class of models that contains the truth. Neither supplies the other's hypothesis. In particular **nothing about his being a
market gives the class or the soundness of the charge** (RESULT §4.3): the two worlds of the instance reveal the same record until $d$ or $h$ is sent, so
his prices agree in them until then.

## 4. Open

1. **A class and a charge an inductor adviser can hold.** *Idea, not examined:* take as the pessimistic charge the largest of his market's forecasts of the
   event over a declared family of conditions, in place of a supremum over models. Whether any such family gives a sound charge is the question; Theorem N
   says some restriction of the world is unavoidable.
2. **Which event to list.** The cap protects what is listed. A decisive mistake has to be declared as an event of the record, with the act and the fact it
   turns on; completeness of the list has no check.
3. **A budget that evidence replenishes**, and the number of sendings a given budget buys before a lock-out is removed, as a rate.
4. **A single decision of hers.** An approval whose downside varies in severity, and a shutdown decision, are single decisions that the long-run lines do
   not cover (item 215); whether the cap with such a decision as the listed event gives anything of the form of the main page's conditional proposition on
   deference (`STATEMENT.md` §6) is not examined.

These are item 217.
