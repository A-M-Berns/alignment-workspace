# Follow-up: the sign-off recorded, the representation amended, and the lemma in Lean

Dispatched 2026-12-06 by the maintainer through a Claude Opus 5.5 session, which wrote this
prompt (the round's first prompt was written by a Claude Fable 5.2 session). You are the
executor. Same branch (`round/2026-12-05-two-inductor-representation`, pull request #156, head
`92be34fb` when this was written), same write scope as `PROMPT.md` here, with two additions:
`DECISIONS.md` (one ruling entry, and the removal of the *Awaiting the author* entry it
answers), and **one new Lean file** under `lean/Workspace/Deference/Contrib/`. Read `AGENTS.md`,
then `PROMPT.md` and `REPORT.md` in this directory, the round's `READING.md` and
`REPRESENTATION.md`, and `intake/REPRESENTATION-amendments.md` in the round directory.

## 1. Why

The maintainer read `REPRESENTATION.md` and signed off choices (a) to (e) with three
amendments: existence of the adviser is required for every theorem; the transient is to be
supplemented by a strong theorem on a listed one-off catastrophe; and, with a disclosing
reference plan, publication has charge zero. `intake/REPRESENTATION-amendments.md` states the
ruling, the amended targets (E1, T3 and their necessity statements) and the amended order of
proof. His words for the record: on (a), "any choices we make we need to show that the advisor
is shown to actually be able to exist, that's crucial"; on (b), it "seems ok but we should try to
supplement by a strong one-off-catastrophe theorem in this setting alongside the learning
stuff"; on (c) to (e), "fine". An outside design review of the amended setting is running
separately; its findings will come in a later follow-up, not this one.

**The point of B is feasibility.** The whole plan rests on the lemma of `READING.md` §9. A
precise negative result (which of its points (a)–(d) fails, with a counterexample) is as useful
as a proof and must be reported as plainly.

## 2. Deliverables

Commit and push after each lettered deliverable; keep the pull request body current, finalised
before the last CI wait; auto-merge off.

**A. The ruling and the representation.**

1. `DECISIONS.md`: one dated entry for the maintainer's ruling, stating the sign-off and the
   three amendments as rules (wording from the intake's first section); remove the *Awaiting
   the author* entry `open--two-inductor-representation-sign-off` that it answers.
2. `REPRESENTATION.md` amended in place, still at most 450 lines: the opening says the
   proposal is signed off with amendments (pointing at the entry); §3(b) and §4 obstacle 7 and
   §5's P2 and P3 reflect amendment 3; §5 gains E1 and T3 with their necessity statements, each
   marked *target, not proved*; §6 becomes the amended order. Mark it as the signed-off
   representation, not a proposal. Keep the intake's honest caveats (T3 not inductor-native;
   existence for a countable model class open).

**B. Lean: the lemma in its smallest form** (`REPRESENTATION.md` §6 step 1). One new file, for
example `lean/Workspace/Deference/Contrib/CalledOffBet.lean` (name provisional). Over the pinned
library's `Trader`, `Strategy`, `EF`, `DeductiveProcess`, `History` and `Trader.Exploits`
(read their definitions in `Framework/Criterion.lean` first).

- *Setting.* A market `P : History`, a deductive process `DP`, forecast days `d k` strictly
  increasing, and for each `k` sentences `ψ k` (the condition) and `φ k` (a binary target), with
  `ψ k` and `φ k ∧ ψ k` decided in `DP.D (d (k+1))` (settled before the next forecast day). The
  realised indicators are data fixed by `DP` (for every world consistent with the completed
  stage they take the same value).
- *Trader.* Note that `Trader.strat : (n : ℕ) → Strategy n` is an arbitrary function at the
  meta level, while each trade coefficient is an `EF` (a feature of prices). So the stake can be
  a rational constant chosen from realised past outcomes (settled wealth), and the forecast
  ratio can be an `EF`: `1/max(η, a)` is `(1/η) · safeRecip(a · (1/η))` with the library's safe
  reciprocal, and `min(x, 1)` is expressible with `max`. On day `d k` the trader buys `β k`
  shares of `φ k ∧ ψ k` and sells `β k · c k` shares of `ψ k`, with `c k` the floored, capped
  conditional price; on other days it does nothing.
- *Theorem.* With realised count `N n = #{k < n : ψ k holds}` tending to infinity and the floor
  summable: if `¬ Tr.Exploits P DP` for the two traders (one per sign), then the average of
  `1_{φ k} − c k` over the realised occasions before `n` has `limsup ≤ 0` and `liminf ≥ 0`. If
  the cleanest true statement needs an extra hypothesis (for instance on incoherent prices,
  `P(φ ∧ ψ) > P(ψ)` at a forecast day, or a bound on the floor's cost), state it, and say in the
  report whether an inductor meets it.
- *Also:* the payoff identity of the called-off trade as its own lemma; an instance (inhabitation
  witness) on a small explicit market and process where the hypotheses hold and the realised
  occasions have density zero; and, if within reach, the menu version (finitely many mutually
  exclusive conditions bet on together).
- If the full theorem is not within reach, prove the strongest honest part (for example the
  payoff identity and the wealth bound along a fixed realised sequence) and state exactly what
  is missing. **Do not** weaken the target silently, and do not use `sorry`, `axiom`, or new
  `maxHeartbeats` options.
- `#print axioms` on every declaration; the three axioms only.
- Register the theorem `lean-proved` in `projects/normativity/CLAIMS.md` with a provisional id
  if, and only if, it is proved in the form stated or a form the report shows is equivalent for
  the representation's use; its inhabitation witness must exist.

**C. The record.** `README.md`, `CURRENT.md`, `PROVENANCE.md` rows (the Lean file's row in
`lean/Workspace/Deference/Contrib/PROVENANCE.md`); `state/rounds.json`; item 187's node: what B
established for (L1) to (L3); item 91's node: that E1 now depends on it, and what it must give;
item 190's node: a pointer to T3. File a new item only for an obstacle no existing item covers.
Map: a formal result for a registered theorem; run the checker; commit the three regenerated
files. Your own handle under `handles` in `graph/policy.yaml` if your model has none.

**D. Gates and report.** The Lean build of the new file through
`~/.claude/scripts/safe-lake.sh`; `python3 tests/run.py` and `python3 tests/audit_axioms.py` in
the background with long timeouts, waited for; `checkers.graph`, `checkers.workspace_state
--check`, `site/build.py`. Append a section to `REPORT.md` (its own attribution block: prompt
author Claude Opus 5.5, executor as you are); stage it before `tests/run.py`. After the last
push wait for every CI check on the head and report each one's final state.

## 3. Constraints

As `PROMPT.md` §3, except that one new Lean file is now in scope; no existing Lean file, checker,
test or workflow is edited. Commits carry `Model:` naming the executor model accurately
(yourself) and `Prompt-author-model: Claude Opus 5.5 (Anthropic)`, are signed off, and carry no
co-author line and no generated-with footer; the pull request body likewise. Do not contact any
outside model. Nothing private. The maintainer's rulings in `PROMPT.md` §1 still bind.

## 4. On return

Write the same text to `/tmp/twoind-followup-FINAL.md` as your last message: the commits; the
ruling's anchor; the sections of `REPRESENTATION.md` changed; for B, each declaration with its
axioms line, the exact statement proved, any added hypothesis and whether an inductor meets it,
or exactly what failed and why; the witness; whether a registry entry was made; items edited or
filed; each gate's result and each CI check's final state on the head; anything in this prompt
that did not check out; anything you could not do.
