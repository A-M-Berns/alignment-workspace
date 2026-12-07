# Third follow-up: the existence proof on paper, and the one-off theorem in Lean

Dispatched 2026-12-06 by the maintainer through a Claude Fable 5.2 session, which wrote this
prompt. You are the executor. Same branch (`round/2026-12-05-two-inductor-representation`, pull
request #156, head `2361b97a` when this was written; the merge stays reserved and the
maintainer has said it is not wanted yet). Write scope as `PROMPT-followup-2.md`, and in
addition **one new Lean file** under `lean/Workspace/Deference/Contrib/` for stream 2. Read
`AGENTS.md`, then the three earlier prompts and `REPORT.md` here, the round's
`REPRESENTATION.md` (§5: E1′, T3′, N4, T4; §6), `READING.md`, the two Lean files of this pull
request, and `lean/Workspace/Deference/Contrib/ExposureGate.lean` with the companion section of
`projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/STATEMENT.md`.

## 1. Why

T1's three inequalities are in Lean for a market the test traders do not exploit. Two things
the maintainer ranks next, to be worked **concurrently**:

- **Stream 1, on paper.** That such a market exists for a causally generated record with a
  genuinely random exploration coin (E1′), that the test traders belong to the class it is
  built against, and that the coin gives balance (B4). His standard (`DECISIONS.md`,
  `2026-12-06--two-inductor-existence-embeddedness-one-off-usefulness`): a confident proof on
  paper is what matters; a full Lean proof is later work.
- **Stream 2, in Lean.** The one-off catastrophe theorem in its certified form (T3′), with a
  finite-state witness, and a first result on the version with no coverage assumption (N4),
  which is on the critical path.

**How to run the two streams.** They touch disjoint files (stream 1: new Markdown files in the
round directory; stream 2: one new Lean file). Run them concurrently with subagents in this
worktree, each told its files and told to touch nothing else and to make no commit; you
integrate, commit and push each stream when it is done, and do the shared record (C) and the
gates (D) yourself, once, at the end. Lean builds go through `~/.claude/scripts/safe-lake.sh`
only. If concurrency proves unworkable, do stream 2 first, then stream 1, and say so.

## 2. Deliverables

**Stream 1. `EXISTENCE.md` and `BALANCE.md`** in the round directory. Mathematics written to be
checked by a reader with the paper open: numbered definitions, statements and proofs; every
step that is routine by the paper is cited to the paper's own lemma (Garrabrant et al. 2016,
arXiv 1609.03543, section 5 and its appendix) and to the library file that formalises it
(`lean/.lake/packages/agentFoundations/LogicalInduction/Construction/`: `MarketMaker`,
`Budgeter`, `TradingFirm`, `LIA`, `MachineTraderEnumeration`), and every step that is new is
proved in full. Read those sources first-hand; where you could not, say so.

1. `EXISTENCE.md`:
   - **Definitions.** The causal record interface (revealed prefix by day; the within-day order:
     prices, proposal, coin, execution, record); a *causal record-aware trader* (its day-`n`
     strategy is a function of the revealed prefix and past prices, continuous in the day's
     prices, within the declared resource bound) and an effective enumeration of them; an
     *environment* (any rule, computable or not, giving the next record entries from the
     revealed prefix, his proposals and outside randomness, keeping the deductive process
     consistent and revealing each episode's quantities within the declared delay); the
     coupled run.
   - **Theorem E1′**, stated exactly: one market algorithm, a function of the revealed prefix
     and past prices only, such that for every environment the coupled run is well founded and
     no trader of the enumeration exploits the market relative to the run's deductive process.
   - **Proof**, in the paper's order: the price-selection step with the prefix held fixed
     (the fixed point uses continuity in the day's prices only); budgeting against the worlds
     consistent with the *revealed* stage, and why a budgeted trader stays within budget under
     every consistent continuation of the record; the combination of the enumeration with
     summable weights; the exploitation argument (if a trader of the class exploited the
     market, the combined trader would, which the price selection rules out). For each of the
     seven steps listed in `REPRESENTATION.md` under E1′, a numbered subsection saying what
     the paper proves, what changes, and the proof of what changes.
   - **The test traders are in the class.** For the account traders of `CalledOffLearner.lean`
     (stake as a rational function of realised earlier outcomes and earlier prices; coefficients
     as expressible features; one aggregate threshold portfolio of mesh `M_k`): the resource
     bound they meet, what growth of `M_k` and of the days `d_k` it needs, and what the record
     interface must expose and when.
   - **Corollary.** The adviser of `REPRESENTATION.md` §1 run on this market, in any
     environment satisfying T1's conditions on the record, satisfies the hypotheses of
     `Learner.T1` that are not conditions on the record.
   - **A confidence section**: for each step, *routine by the paper* / *proved here* / *argued,
     with the gap named*. Do not smooth a gap over. If a step fails, say so and give the
     nearest true statement (for instance existence against a smaller class, or with the
     market allowed more time).
2. `BALANCE.md`: a probability space carrying the coin; the selection rule and the fair split
   as in `REPRESENTATION.md` §2 (selection only where his proposal is not the reference plan;
   a fair coin independent of everything revealed before it); the statement that for each
   coordinate the two averages of the reference forecast over sampled A-starts and R-starts
   agree in the limit, almost surely on the event that the selected count diverges; a full
   proof (a martingale strong law for bounded differences, or Azuma–Hoeffding with
   Borel–Cantelli along the selected count); and what measurability the forecast needs, tied to
   the within-day order of `EXISTENCE.md`.

**Stream 2. Lean: T3′ and N4.** One new file (for example `CertifiedGate.lean`, name
provisional). No `sorry`, `axiom`, `maxHeartbeats`; `#print axioms` on everything. Read
`ExposureGate.lean` first and reuse what fits (its `World`, `cap_from`, potentials) and
`DesignExploration.Drift.Ker` for finite kernels with expectations by recursion.

1. **T3′ for a finite horizon, uniformly in the horizon.** A finite controlled process
   (finite histories, non-negative transition weights), candidate models, safety potentials
   `U_μ ∈ [0, 1]`, equal to `1` once the event is observed and superharmonic under the
   reference policy; charges that upper-bound the worst rise of the potential over the current
   candidate set; a lifetime budget `Λ`. Theorem: under the true model `μ*`, the probability
   that the event occurs within `n` steps is at most `U_{μ*}(h_0) + Λ + (the probability that
   μ* leaves the candidate set within n steps)`, for every `n`. Proved by stopping at the first
   exclusion, never by conditioning on no exclusion.
2. **Coverage for the relative-threshold rule.** With prior weights `w_μ` and the candidate
   set `{μ : posterior ≥ δ · w_μ}`: the probability under `μ*` that `μ*` is excluded within `n`
   steps is at most `δ` (the finite-horizon maximal inequality for the likelihood-ratio
   process, proved by induction on the tree if Mathlib's form does not fit). If this part does
   not go through, leave coverage as the named hypothesis of part 1 and say exactly what is
   missing.
3. **A finite-state witness** in which the gate blocks an act early and, after an observation
   that refutes the pessimistic candidate, permits it; with the bound of part 1 computed.
4. **Necessity.** (a) Without the budget: an instance where each act's charge is within any
   fixed per-step tolerance and the event's probability tends to one. (b) **N4, first form**:
   for a rule that departs from the reference plan at a history on the strength of anything
   other than a covered candidate set, two environments that agree on everything revealed up
   to that history, in one of which the departure brings the event about with probability
   above a given `b < 1`; stated as a theorem about an arbitrary decision rule on a small
   explicit type of histories, so that it reads: a bound below `b` over both environments
   forces the reference plan at that history. Say plainly in the docstring and the report how
   far this is from the general N4 of `REPRESENTATION.md`.
5. Register what is proved with a witness, `lean-proved`, provisional ids, answering item 190
   (and 196 for 4(b)).

The unending-horizon form of T3′ (Fatou), and anything about computability of the gate, stay
on paper: one page, `ONEOFF.md`, in the round directory, with the passage from "for every `n`"
to "ever" written out.

**C. The record** (you, once, after both streams): `REPRESENTATION.md` §5 and §6 point at what
is now proved or written (targets not proved stay marked); `README.md`, `CURRENT.md`,
`VERIFICATION.md`, provenance rows; `state/rounds.json`; items 91, 187, 190, 196; map nodes and
improvement claims for registered results, including the improvement claim still missing for
the first follow-up's result; the round `run.py` gains exact checks for the witness's numbers;
checker run; the regenerated files.

**D. Gates and report**, as before; append a section to `REPORT.md`. After the last push wait
for every CI check on the head and report each one's final state.

## 3. Constraints

As `PROMPT-followup-2.md` §3, with: three Lean files of this pull request in scope, none
changed except the new one unless a docstring pointer needs it; no existing Lean statement or
proof changes. `Model:` names yourself; `Prompt-author-model: Claude Fable 5.2 (Anthropic)`.
Stream 1 is `ci-only` prose and is not a registered claim: its documents say at the top that
they are proofs on paper, checked by no machine and not yet by an outside reader. Do not
contact any outside model (an outside mathematical review of stream 1 will follow this round).
Claim ceilings: do not write that the adviser "is a logical inductor" in the library's sense;
do not write that T3′ follows from logical induction; N4's first form is an instance-level
theorem.

## 4. On return

Write the same text to `/tmp/twoind-followup3-FINAL.md` as your last message: the commits;
whether the streams ran concurrently; for stream 1, the theorem as stated, the confidence table
verbatim, every named gap, and each source not read first-hand; for stream 2, each part with
its exact statement and axioms, or exactly what failed; registry entries; items; each gate and
each CI check's final state on the head; anything in this prompt that did not check out;
anything you could not do.
