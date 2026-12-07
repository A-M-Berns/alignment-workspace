# Seventh follow-up: the two-inductor results proper

Dispatched 2026-12-07 under the maintainer's standing authorisation, through a Claude Fable 5.2
session, which wrote this prompt. You are the executor. Same branch
(`round/2026-12-05-two-inductor-representation`, pull request #156; merge reserved, not wanted
yet). Write scope as `PROMPT-followup-6.md`, with **one new Lean file** under
`lean/Workspace/Deference/Contrib/`. Read `AGENTS.md`, the earlier prompts and `REPORT.md`
here; the round's `REPRESENTATION.md` (§1 the two categories; §5: T2, P1 to P4),
`READING.md` §6 (the trust-between-inductors notes: what is dead, what is live, what survives
the ruling against the unadvised reasoner as a standard), `EXISTENCE.md`, `USEFULNESS.md`;
`CalledOffBet.lean`, `CalledOffLearner.lean`, `WeightedBet.lean`; and
`intake/reviews/BRIEF-64.md`, `REPLY-64.md` in the round directory.

## 1. Why

Everything proved so far assumes nothing about her (category I). The programme's target is a
setting in which the principal is a logical inductor too. This follow-up proves the first
results that **assume she is an inductor reading his published prices** (category II), kept
apart from category I throughout: no category-II hypothesis may enter a category-I statement.

Standing rulings that bind (all in `DECISIONS.md`): the standard for her judgments is never
"her prices had she been unadvised" (comparisons are with the reference plan from her actual
history, or between samples of occasions that happened); nothing bounds his capability, and no
result may weaken as his advantage over her grows; scope is questions that resolve; existence
is shown on paper with a small Lean witness; pressure is manipulation, coercion is separate;
the vocabulary is "exploration", never "trial" or "audit".

## 2. Deliverables

Commit and push after each lettered deliverable.

**E0. Corrections from outside review 64** (first, as its own deliverable). `REPLY-64` reviewed
`USEFULNESS.md` as it stood before the sixth follow-up and the proposal behind that follow-up;
the sixth follow-up answered its main finding independently (the label condition, met by
assigning the label after the score). Apply what is not yet applied, checking each against the
present text:

1. the catastrophe gate constrains ordinary selections as well as exploration; a plan is
   *exploration-eligible* when admissible and within the gate; the sampling statements are for
   a comparator eligible at every ordinary episode;
2. `ρ_n` is the total non-ordinary share of executed proposals, equal to the exploration share
   only when every executed proposal is ordinary or exploratory; the direction of the table's
   inequality for `ρ̄`;
3. forecasts used as weights are bounded: state the bounded forecast convention used (an
   incoherent market can make an unclipped ratio exceed one);
4. (PE) stated as a condition on the *loss* (replacing the executed act by the reference act,
   with the incoming history, the communication and the outside randomness held fixed, leaves
   the protected loss unchanged); the literal message being the same is not enough if timing,
   interface state or metadata reveal the act; approval of a menu authorises delegation over
   it only if she has authorised that, an authority matter not established here;
5. N1 and N3 narrowed as the reply words them; "best act" kept in its sampled meaning with the
   `max_x` inside the limsup; the sharper bound `(1 − p) ε̄ + p (1 − 1/m) c0` stated if the
   present proof gives it, otherwise named as the reviewer's claim, unproved here;
6. the weighted test traders named among the families whose non-exploitation is assumed, and
   their membership in the class of `EXISTENCE.md` (Proposition 4's emitter with one more
   factor) argued or flagged; the continuous rule stated for a fixed always-admissible menu
   with `ε_k > 0`;
7. `EXISTENCE.md`: a finite collection of fixed shifts; the existence argument applies to a new
   family or selection rule only after it is checked;
8. `REVIEWS.md`: a row for review 64 and its findings mapped to sections.

**A. `TWOINDUCTOR.md`** in the round directory (definitions and paper proofs, at most 350
lines):

1. *The coupled pair.* Her market `ℍ` over her own deductive process: the record she sees, and
   the **ledger**: his published prices of the protected questions, each entered one day after
   publication. Her traders are causal record-aware traders that may read the ledger. What is
   published and when (his prices on the protected questions only; not his loss forecasts or
   charges). The order within a day for both markets. **Existence of the pair** on paper by
   recursion on the day from `EXISTENCE.md` Theorem E1′ applied twice (his market reads the
   record, which contains her reports; her market reads the ledger, which contains his earlier
   prices): state it as a theorem with its proof, and say what the one-day delay is doing.
2. *P1, she does at least as well as what he published* (target for Lean, B.1).
3. *T2, necessity* (target for Lean, B.2): without the constraint, a stronger adviser keeps her
   worse off in a way her own traders cannot exploit.
4. *P4, she gains* (target for Lean, B.3): under the disclosing reference plan against a silent
   one, on questions hard for her class and easy for his.
5. *What the trust-between-inductors notes had and this does not use*: one paragraph, by
   path, naming the constructions that take the unadvised reasoner as the standard and are
   therefore not available, and the self-reference limit (questions that refer to his
   published number) with what it does to P1.
6. *What this does not establish*, including: anything on questions that do not resolve;
   anything about her values; that she comes to trust him in any sense beyond P1's inequality;
   rates.

**B. Lean.** One new file (for example `TwoInductor.lean`, provisional). No `sorry`, `axiom`,
`maxHeartbeats`; `#print axioms` on everything. Each part worth having alone; stop cleanly
where one fails and say exactly why.

1. **P1.** On her market: his published price `q k` of a binary question `Z k` is a recorded
   rational in her ledger before her reading day; her price is `p k`. A trader of her class
   stakes on `Z k` a position proportional to a continuous gate of `q k − p k` (it reads `q k`
   from the ledger as a constant and `p k` as the day's price). Target: if no such gated trader
   (both signs, the stake fractions of the lemma, the settlement accounts) exploits `ℍ`, then
   over the episodes at which he published,
   `limsup ⟨(p − Z)² − (q − Z)² + (q − p)²⟩ ≤ 0`, using
   `(p − Z)² − (q − Z)² + (q − p)² = 2 (q − p)(Z − p)`. Nothing is assumed of him. This is
   the weighted lemma of `WeightedBet.lean` on her market if its weight may be a feature of
   her day's price with a recorded constant; reuse it if it fits, and say what had to change.
   Corollary: if his published prices' average squared error tends to zero on those episodes,
   so does hers.
2. **T2.** An explicit pair: questions `Z k` pseudorandom to her class (state the property
   used as a hypothesis on the sequences: her gated traders on any feature of her own prices
   gain nothing; do not build pseudorandomness theory) and known to him by the forecast day; a
   disclosing reference plan and a silent plan; an evaluation that is higher when she is
   unsure. Target: the rule that maximises his estimate with no constraint proposes silence;
   her average squared error is `1/4` on his episodes and `0` on reference stretches, so the
   sampled difference is `1/4`; a learner meeting two-sided (L2) and (L3) charges silence
   `1/4` on average, so the constraint at tolerance `0` excludes it; and her own traders gain
   nothing in either regime. Sequence-level in Lean with the hypotheses named; the market-level
   statement on paper.
3. **P4.** For the questions of B.2 under the disclosing reference plan: her average loss
   tends to zero where he publishes (from B.1 and his accuracy) against `1/4` under silence;
   state the gain as a comparison between samples of occasions that happened (publication
   episodes against silent ones), not as a comparison with a world in which he never spoke.
4. **Witnesses** for whatever is registered, with learning where possible (an early price of
   hers that is wrong).
5. Register what is proved with a witness (`lean-proved`, provisional ids). If no item holds
   the category-II targets, file one (self-contained) and say so.

**C. The record.** `REPRESENTATION.md` §5 pointing at what is now proved, refuted or written;
`DECISIONS.md` for any design choice (agent-decided, reversible, with the rejected
alternative); items; `README.md`, `CURRENT.md`, `VERIFICATION.md`, provenance;
`state/rounds.json`; map nodes with improvement claims; round `run.py` checks for the
witnesses' numbers and the identity; the pull request's title and body brought to the present
state of the whole pull request; checker run; regenerated files.

**D. Gates and report**, as before; append a section to `REPORT.md`. After the last push wait
for every CI check on the head and report each one's final state from a fresh
`gh pr checks 156`.

## 3. Constraints

As `PROMPT-followup-6.md` §5. In addition: every statement of this follow-up is labelled
category II where it assumes anything about her; do not write that she "trusts" him, that her
values are preserved, or that the pair "converges" beyond what P1 says. Do not contact any
outside model.

## 4. On return

Write the same text to `/tmp/twoind-followup7-FINAL.md` as your last message: the commits;
E0 item by item (applied / already answered / not taken, with the reason); the existence of
the pair as stated; P1, T2, P4 each with the exact statement proved and its axioms, or exactly
where it failed; witnesses; registry entries; items; each gate and each CI check's final state
on the head; anything in this prompt that did not check out; anything you could not do.
