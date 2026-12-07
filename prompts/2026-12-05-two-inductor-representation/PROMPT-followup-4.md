# Fourth follow-up: the paper proofs repaired after their mathematical review

Dispatched 2026-12-06 by the maintainer through a Claude Fable 5.2 session, which wrote this
prompt. You are the executor. Same branch (`round/2026-12-05-two-inductor-representation`, pull
request #156, head `caccb491` when this was written; merge reserved, not wanted yet). Write
scope as `PROMPT-followup-3.md`; **no Lean file changes** except a docstring pointer if a
section number moves. Read `AGENTS.md`, the earlier prompts and `REPORT.md` here, the round's
`EXISTENCE.md`, `BALANCE.md`, `ONEOFF.md`, `REPRESENTATION.md`, and
`intake/reviews/BRIEF-62.md`, `REPLY-62.md` in the round directory.

## 1. Why

`REPLY-62` is an outside mathematical review of the three paper proofs (`BRIEF-62` is the
three documents with identifiers replaced by `[ref]`). Its judgment: the core of E1′ is a
sound causal existence construction with modest repairs; `BALANCE.md`'s argument is sound; the
passage to the unending horizon in `ONEOFF.md` is sound, but its computability example is
wrong and one remark is false; and **the application to the test traders is not complete**:
Proposition 4 (membership of the test traders in the class) does not follow from (R1) to (R4)
as written. The maintainer's standard for existence is a confident proof on paper. This
follow-up brings the three documents to that standard or says exactly what still stands
between them and it.

## 2. Deliverables

Commit and push after each lettered deliverable.

**A. `EXISTENCE.md`.**

1. *Conventions fixed once* (`REPLY-62`, the list under the computability of Λ): effective
   encodings of sentences, stages, rational prices and strategy expressions; the enumeration
   of machines with integer polynomial clocks; malformed and forbidden oracle queries;
   charging and interrupting long oracle answers; strategy validation, expression evaluation
   and the syntactic bound `C_n`; the order of the rational price search; the value of Λ on
   the empty prefix; the norm convention (it bounds absolute world value, cash included).
2. *The generalised budget property proved directly* (the first-violation argument of
   `REPLY-62`), before Lemma 2, so that step (ii) does not rest on a reading of the paper's
   hypotheses; exploitation-preservation likewise; the finite propositional skeleton over
   which plausible worlds are scanned, including the support of earlier holdings.
3. *The price-selection bound proved independently* (the clipped fixed point; the bound over
   every Boolean world; rational points near the fixed point), so that step (i) stands
   without the citation.
4. Lemma 1 weakened to agreement along the fixed run; the rearrangement in step (iv).3
   justified; "a trader performs no arithmetic on prices" corrected to a statement about the
   test traders' implementations.
5. Theorem E1′ (b) restated with total causal rules for every step (proposal, selection,
   execution, history extraction, record generation) and a fixed realisation of outside
   inputs; consistency kept as what makes non-exploitation meaningful.
6. **Proposition 4 replaced and proved.** Statement as in `REPLY-62` (one clocked record-query
   machine, independent of the stages and the prices, whose realised strategy sequence equals
   the test trader on every admissible record). Hypotheses stated in full: forecast-day
   decoding, every mesh and varying parameter computable in time polynomial in the trading
   day; every mesh used on a day bounded by a polynomial in *that* day (the shifted meshes
   included); sentence families generated in polynomial time with a polynomial-time Boolean
   evaluation from the record literals; each designated record atom with one stable truth
   value, its literal present by the settlement deadline and its opposite never. Proof: the
   emitter's loops written out, with polynomial bounds on query cost, work and encoded output
   (sentence names, numerators and denominators, indices, the expression tree, every repeated
   wealth expression), and the rank check that earlier-account wealth factors use only price
   coordinates available by the trading day. If a bound does not close, say which and give
   the nearest true statement.
7. The score thresholds: the record carries threshold literals of the normalised score (the
   representation already names them); the corollary restated with its sure and almost-sure
   parts separate, and restricted to families sharing one forecast schedule unless you
   supply the decoding and bounds for separate schedules (G2).
8. The confidence table redone against the repaired text, each row with its class and what it
   now rests on.

**B. `BALANCE.md`.** The qualifications of `REPLY-62`: order within the day does not imply
fairness (the fairness hypothesis is separate); what Theorem B and Proposition C use is
measurability before the coin, not "fixed before the proposal"; the smaller-filtration remark
made conditional on its extra hypotheses or removed; the null set depends on the environment
and the weight sequence (countably many may be combined); the definition of "almost surely on
the event"; and the exact definition of the count of executed proposals checked against
`Learner.T1`'s `hP` (read the Lean), with the consequence stated.

**C. `ONEOFF.md`.** Base cases of the identification stated; the false supermartingale remark
replaced by `REPLY-62`'s statement; the computability example replaced (a uniform family whose
reference-policy probability is `1` or `0` as a machine halts; a single model with a
non-computable probability by first selecting an index with probability `3·4^{-e}`); the
conditions for an effective gate (effectively given rational kernels, certified rational
upper bounds, a rational budget, restart at null histories); the finite-state claim restricted
to a process with an effective finite-state representation under the reference policy and an
absorbing target set.

**D. The record.** `REPRESENTATION.md` where a hypothesis it lists changes (the conditions on
meshes and literals; the sure/almost-sure split); `REVIEWS.md`: a row for review 62 and a
table mapping each of its findings to the section that answers it; `CURRENT.md`, `README.md`,
`VERIFICATION.md`; the round `run.py`: exact checks of the small numeric facts used
(`Σ 2^{-k-b} b = 2`, `Σ_{e≥1} 3·4^{-e} = 1`); item 91's node: what is now proved on paper and
what the later Lean work would need. Checker run; regenerated files.

**E. Gates and report**, as before; append a section to `REPORT.md`. After the last push wait
for every CI check on the head and report each one's final state.

## 3. Constraints

As `PROMPT-followup-3.md` §3. The three documents remain proofs on paper, `ci-only`, not
registered claims; their headers say they have now had one outside reading and name what it
did not check (the cited paper's exact wording; the library's declarations). Do not write that
existence is "proved" without that qualification; do not write that the adviser is a logical
inductor in the library's sense. Do not lengthen where a sentence can be cut: the repairs add
proofs, and the prose around them should get shorter.

## 4. On return

Write the same text to `/tmp/twoind-followup4-FINAL.md` as your last message: the commits;
Proposition 4 as now stated, whether its proof closes, and every bound that did not; the new
confidence table verbatim; for each finding of `REPLY-62` the section answering it; what
`hP` is in the Lean and what follows for `BALANCE.md`; each gate and each CI check's final
state on the head; anything in this prompt that did not check out; anything you could not do.
