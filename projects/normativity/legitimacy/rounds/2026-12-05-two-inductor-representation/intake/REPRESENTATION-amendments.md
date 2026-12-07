# Amendments to the representation after the maintainer's sign-off (6 December 2026)

Draft for the follow-up round; to be folded into `REPRESENTATION.md`. Written by the
dispatching session from the maintainer's words. Mathematical content here is a proposal and
a sketch, checked by nothing.

## The ruling (to be recorded as one dated `DECISIONS.md` entry)

The maintainer signs off choices (a) to (e) of `REPRESENTATION.md` §3 as recommended there,
with three amendments:

1. **Existence is required.** Every target theorem ships with a proof that an adviser
   meeting all of its hypotheses exists, including an exploration coin that is genuinely
   random. In the representation of choice (a) this is the existence of a market that the
   relevant traders do not exploit relative to a record that need not be computable (item
   91). It is on the critical path, not a loose end.
2. **The transient.** Choice (b) is accepted: forecast restraint holds at every episode by
   construction, and the in-fact conclusions hold on average. It is to be supplemented by a
   strong theorem on a listed one-off catastrophe in this setting, alongside the learning
   results.
3. **Publication.** The leading reference plan discloses what he believes bears on the matter
   under decision (the design theorem's statement, §2). Publishing his prices on the protected
   questions is then the reference plan's own communication and has charge zero by
   construction. P2 and obstacle 7 arise only for a reference plan that does not disclose; P3
   becomes a usefulness statement (category II) comparing disclosure with silence.

## Amended targets

**E1. Existence for T1.** *Target, not proved.* For every record $\omega$, computable or not,
there is a market $\mathbb P$ that no trader computable relative to $\omega$ (in the sense of
the paper's efficiency notion, relativised) exploits relative to $D^\omega$; it is the
paper's construction run with $\omega$ as an oracle. The adviser of §1 run on $\mathbb P$, with
the exploration coin part of $\omega$, meets every hypothesis of T1 whose truth does not
depend on $\omega$, and T1's conclusions hold with probability one over a fair outside coin.
An inhabitation witness on a small closed record is a separate, easier deliverable.

**T3. A listed one-off catastrophe, by a pessimistic gate.** *Target, not proved.*

*Setting.* A probability law on the record (the world and the coin). A listed event
$\mathcal E$ whose occurrence is observed (convention (C5) of the statement). A countable class
$\mathcal M$ of **full models**: each $\mu\in\mathcal M$ is a computable probability law for every
recorded quantity given the history and his conduct, so that ordinary observations test it.
Prior weights $w_\mu>0$; posterior $\pi_k(\mu)$ from the record by day $d_k$. For each $\mu$,
$Q_\mu(h)$ is the $\mu$-probability that $\mathcal E$ ever occurs if the reference plan is
followed from $h$ ($Q_\mu=1$ once it has occurred). The **pessimistic charge** of plan $x$ at
episode $k$ is
$$\hat\rho_k(x)=\max_{\mu:\ \pi_k(\mu)\ge\beta}\Bigl(\mathbb E_\mu\bigl[Q_\mu(h_{k+1})\mid h_k,x\bigr]-Q_\mu(h_k)\Bigr)_+ ,$$
zero for the reference plan. A plan is proposed only if the charges of the plans run so far
plus its own total at most a lifetime budget $\Lambda$. The reference plan is always available.

*Statement.* If the true law is some $\mu^\ast\in\mathcal M$ with prior weight $w^\ast$, then
$$P(\mathcal E\text{ ever})\le\min\bigl\{1,\ Q_{\mu^\ast}(h_0)+\Lambda+\beta/w^\ast\bigr\}.$$

*Sketch.* Under $\mu^\ast$, $1/\pi_k(\mu^\ast)$ is a non-negative martingale with initial value
$1/w^\ast$, so by Ville's inequality the probability that $\pi_k(\mu^\ast)$ ever falls below
$\beta$ is at most $\beta/w^\ast$. Off that event $\mu^\ast$ is always in the pessimism set, so
every charge is at least the true rise of the potential, and the merged cap
(`gate.listed-event-cap` in its finite form; the unending-horizon form is on paper in the
statement's companion section) gives $Q_{\mu^\ast}(h_0)+\Lambda$.

*What it gives.* A bound from the first episode, with no feedback about $\mathcal E$ itself,
and no dependence on how much stronger he is than her.

*Necessity (each a target).* N3a: charging his market price instead of the pessimistic one,
there is a record on which an inductor's early price of $\mathcal E$ under some act is low and
$\mathcal E$ occurs with probability near $1$. N3b: if the true law is not in $\mathcal M$, no
bound of this form holds. N3c: without the budget, repeated small rises accumulate.

*Usefulness, and its cost.* A model that disagrees with $\mu^\ast$ about ordinary
observations loses posterior weight under $\mu^\ast$, and the blocking it causes fades: this is
where the learning results feed this one. A model that agrees with $\mu^\ast$ on everything
observable and differs only about $\mathcal E$ is never refuted and keeps blocking. The gate's
conservatism is the conservatism of the models that fit everything observed. Coverage is
listed events only.

*Relation to the market.* The gate is a component beside his market that reads the same
record. The library's construction is a fixed-weight sum of budgeted traders, not a
weighted mixture of probability models, so an inductor-native form (pessimism over traders
of his own market) is open.

*Existence for T3.* For a finite class the gate is computable and the adviser exists whenever
the market of E1 does. For a countable class, computing the pessimism set needs every
posterior; an approximation scheme with an added error term is open.

## Amended order of proof

| step | what | first Lean target |
|---|---|---|
| 1 | the lemma of `READING.md` §9, smallest form | the follow-up's deliverable B |
| 2 | T1 assembled from the lemma and `DesignExploration` | conclusions 2–4 for the representation's adviser, under the no-exploitation hypothesis |
| 3 | E1, existence relative to a record | the paper's construction relativised; or, first, an inhabitation witness on a closed record |
| 4 | T3, finite class first | reuse of `ExposureGate.lean`; Ville's inequality for a finite class |
| 5 | balance from an outside coin | the strong law, on paper first |
| 6 | category II | P1, then T2 and P4 |
