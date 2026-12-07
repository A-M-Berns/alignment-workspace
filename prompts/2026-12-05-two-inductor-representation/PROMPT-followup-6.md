# Sixth follow-up: usefulness with one estimate, and the one-off question without coverage

Dispatched 2026-12-07 under the maintainer's standing authorisation, through a Claude Fable 5.2
session, which wrote this prompt. You are the executor. Same branch
(`round/2026-12-05-two-inductor-representation`, pull request #156; merge reserved, not wanted
yet). Write scope as `PROMPT-followup-5.md`, with **two new Lean files** under
`lean/Workspace/Deference/Contrib/` (one per stream). Read `AGENTS.md`, the earlier prompts and
`REPORT.md` here; the round's `USEFULNESS.md` (§4, §6 N2 and N3), `REPRESENTATION.md` (§5: T3′,
N4, T4), `ONEOFF.md`; `CalledOffBet.lean`, `CalledOffLearner.lean`, `InductorUseful.lean`,
`CertifiedGate.lean`.

## 1. Why

Two open points on the critical path, to be worked **concurrently** on disjoint files, as the
third follow-up did (subagents confined to their files, no commits by them; you integrate,
commit, push, and do the shared record and gates once).

**Stream 1.** The fifth follow-up proved usefulness on samples with two estimates and a test,
and showed (`USEFULNESS.md` §6, N3) that a market can fail the test at every episode, leaving
him at the reference plan for ever: the danger is not excluded. It named what would exclude it:
calibration on sub-samples picked out by his own prices. This stream proves or refutes that.

**Stream 2.** The maintainer's ruling (`DECISIONS.md`,
`2026-12-06--two-inductor-existence-embeddedness-one-off-usefulness`, point 3): on the critical
path, a result, positive or negative, about the one-off theorem with no coverage assumption; or
a negative result about the strongest version with a weaker positive one. And point 2: the line
is not to lean on a separation of the adviser from the world he models. The fourth follow-up
gave one instance (`CertifiedGate.NoCoverage.forces_reference`). This stream settles the
general question in whichever direction it goes.

A precise negative result, with what it shows about the problem, is a result. Do not weaken a
target silently; where one fails say exactly where and give the nearest true statement.

## 2. Stream 1: a price-weighted lemma and usefulness with one estimate

One new Lean file (for example `WeightedBet.lean`, provisional) and `USEFULNESS.md` amended.

1. **The price-weighted called-off lemma.** As `TBet` and its account traders, with the stake of
   episode `k` multiplied by a weight `w k` that is an expressible feature of the prices of
   forecast day `d k` with values in `[0, 1]`. Target: under the hypotheses of `menu_unbiased`
   with "the realised count diverges" replaced by "`Σ_k w_k · 1_{ψ_k}` diverges", the weighted
   average of `Y k − forecast k` over realised occasions, normalised by the weighted realised
   mass, tends to zero in both directions. State exactly what is needed of the weight (rank,
   range, whether it may depend on the forecast itself). If the weighted form is false, give
   the counterexample.
2. **The rule.** One estimate per plan, `g k x`, conditioned on "plan `x` is put forward and
   executed at `k`". An outside draw at each episode: with constant probability `p` explore
   (a uniformly drawn admissible plan); otherwise put forward `y` with probability `π k y`,
   where `π k` is a continuous function of the day's prices, a probability vector supported
   on admissible plans within `ε k` of the best by `g k` (for instance proportional to
   `(g k y − max g k + ε k)_+`). He always proceeds. (B2) holds with `ε k` at every episode.
3. **Usefulness with one estimate** *(target)*: for every plan `x` admissible at every
   episode, `limsup (⟨S⟩ over the exploration occasions of x − ⟨S⟩ over all executed episodes)
   ≤ ε̄ + p · c0`, with no test and no hypothesis that his own choice ever passes one. Route:
   given the day's prices, among the occasions where `x` is put forward the share that are
   explorations is `θ k = (p/m) / (p/m + (1 − p) π k x)`, a continuous function of prices; the
   weighted lemma with weights `θ k` and `1 − θ k`; and a martingale argument for the outside
   draw, whose conditional odds given the prices are `θ k`, to pass from the `θ`-weighted
   pooled sample to the exploration sub-sample and from the `(1 − θ)`-weighted one to the
   own-choice sub-sample. In Lean: the sequence-level theorem with the two transfers as
   hypotheses of the form already used for balance; the probabilistic transfers on paper in
   `USEFULNESS.md`, in full, in the manner of `BALANCE.md` (the variance bound with a random,
   price-dependent normaliser needs care: say exactly what is proved).
4. **N2 revisited**: say why the pooled counterexample of `USEFULNESS.md` N2 does not apply to
   the randomised rule, or show that it does.
5. **A witness** for the lemma with a non-constant weight and with learning; an inhabitant of
   `ByCom` if within reach (the fifth follow-up left it without one).
6. Whether a vanishing exploration share becomes possible this way; if not, why not.
7. Register what is proved with a witness (`lean-proved`, provisional ids), answering items
   103 and 189.

## 3. Stream 2: the one-off theorem without coverage

`NOCOVERAGE.md` in the round directory (on paper, at most 250 lines) and one new Lean file
(for example `NoCoverageGeneral.lean`, provisional).

1. **N4 in general form.** Setting: causal environments in the sense of `EXISTENCE.md` (D3),
   a listed event observed when it occurs, an adviser rule whose proposal at a history is a
   function of the revealed record and of his market's prices (the market of E1′, itself a
   function of the revealed stages). Target: for every such rule, every reachable history `h`
   at which the rule departs from the reference plan, and every `b < 1`, there is an
   environment that agrees with the actual one on everything revealed up to `h`, satisfies
   the conditions T1 places on the record, and in which that departure brings the event about
   with probability above `b`. Consequence to state: a bound on the event's probability that
   holds over all such environments forces the reference plan wherever a departure could be
   catastrophic in some consistent environment; so some restriction on environments (a prior
   assumption) is unavoidable, and say exactly what minimal restriction the construction
   shows is needed. Lean: the general theorem for an arbitrary finite observation and act
   alphabet and an arbitrary rule (generalising `NoCoverage.forces_reference` beyond one fixed
   pair of environments), if the construction is uniform; otherwise the paper proof and the
   strongest instance.
2. **Does being a market help?** The question behind the embeddedness ruling: can any
   property of his market that holds in every environment (non-exploitation by a class of
   traders) give a bound on the event before feedback about it exists? Show that it cannot
   (an environment-pair argument in which the market's prices are identical up to `h`), or
   exhibit what it can give.
3. **T4, a weaker positive result with no model of the whole world.** Examine at least these
   candidates and for each prove it, refute it, or say what it would need:
   (a) *foresight*: he departs only if no trader holding at least a fixed share of wealth in
   his market prices the event, conditional on the departure, above a threshold; what does
   this guarantee, and against which environments (those in which some such trader's price is
   in fact a valid upper bound: is that a coverage assumption under another name?);
   (b) *partial coverage*: a certificate that covers only the event's dependence on his acts
   (a safety potential valid whatever the rest of the world does), not a model of her or of
   the world: the theorem of `CertifiedGate.cap_from` with candidates that are sets of full
   laws sharing one potential; state it and say what is and is not assumed about the world;
   (c) *recognisable kinds with precedent*: departure permitted only in a kind of situation
   in which the event's frequency after such departures has been observed, with a stated
   transfer condition; what the transfer condition must be, and whether it is again coverage.
   The outcome wanted: the weakest assumption under which an anytime bound holds, stated so
   that a reader can see how much less it is than "the true law is among his models", and
   what of the embeddedness worry remains.
4. Register what is proved with a witness, answering item 196.

## 4. The shared record and gates (you, once)

`REPRESENTATION.md` §5 and §6 pointing at what is now proved, refuted or written; items 103,
189, 190, 196; `DECISIONS.md` for any design choice you make (agent-decided, reversible, with
the rejected alternative), including the randomised rule of stream 1 if it stands;
`REVIEWS.md` untouched unless a review is added to `intake/`; `README.md`, `CURRENT.md`,
`VERIFICATION.md`, provenance; `state/rounds.json`; map nodes with improvement claims; round
`run.py` checks for every witness's numbers; checker run; regenerated files. Gates as before;
append a section to `REPORT.md`; after the last push wait for every CI check on the head and
report each one's final state from a fresh `gh pr checks 156`.

## 5. Constraints

As `PROMPT-followup-5.md` §3. No `sorry`, `axiom`, `maxHeartbeats`; `#print axioms` on
everything; no existing Lean statement or proof changes. `Model:` names yourself;
`Prompt-author-model: Claude Fable 5.2 (Anthropic)`. Vocabulary: "exploration", never "trial"
or "audit", in names as well as prose. Do not contact any outside model. Claim ceilings: a
usefulness result on samples for plans he may try; no claim that the one-off bound follows
from logical induction; for stream 2 say plainly which assumption each positive statement
makes about the world.

## 6. On return

Write the same text to `/tmp/twoind-followup6-FINAL.md` as your last message: the commits;
whether the streams ran concurrently; stream 1: the weighted lemma as proved or its
counterexample, the usefulness theorem as proved and each hypothesis left on paper, whether
N3's danger is now excluded, the answer on a vanishing share; stream 2: N4 as proved, the
answer to "does being a market help", each candidate of T4 with its verdict, and the weakest
assumption found; registry entries; items; each gate and each CI check's final state on the
head; anything in this prompt that did not check out; anything you could not do.
