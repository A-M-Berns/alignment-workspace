# Existence: the composed adviser's market, and membership of every test family it needs

Dispatched 2026-12-07 by the maintainer through a Claude Fable 5.2 session, which wrote this
prompt. You are the executor. You have write scope on this branch
(`round/2026-12-07-existence`, cut from `main` after pull request #157 merged as `9bc12f76`)
for: the new round directory `projects/normativity/legitimacy/rounds/2026-12-07-existence/`;
this directory under `prompts/`; the record files named in section 3; and at most one new
Lean file under deliverable C. Read `AGENTS.md` first; it binds you. Orient with
`python3 -m checkers.workspace_state --json`. Then read:

- in `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/`:
  `EXISTENCE.md` (all of it), `BALANCE.md`, `RESULT.md` §§3, 4.1, 4.4;
- in `projects/normativity/legitimacy/rounds/2026-12-07-composition/`: `COMPOSITION.md` §§1, 2,
  4 a, 5, 7, 8, 9; `TRUST.md` §2; `INSTANCE.md` Part II; `INPUTS.md` (input 19 and §4);
  `REVIEWS.md`;
- the pinned library under `lean/.lake/packages/agentFoundations/LogicalInduction/`:
  `Construction.lean` (its header is the map), `API.lean` (the sections on the trader class,
  on building an exploiting trader, and on the criterion), `Framework/Criterion.lean` (the
  feature grammar `EF`, `Trader`, `Exploits`, `DeductiveProcess`, `PolyFueledTrader`,
  `EfficientlyComputable`, `IsLogicalInductor`), `Framework/Efficiency.lean`,
  `Construction/Budgeter.lean`, `Construction/TradingFirm.lean`,
  `Construction/MachineTraderEnumeration.lean`, `Construction/MarketMaker.lean`,
  `Construction/LIA.lean`, `Construction/LIAComputation.lean` (statements, and the structure
  of the dominance proof; not every line of 150 thousand). The library is on the trust chain:
  read it, cite its declarations by name, change nothing in it.

## 1. Why this round, and the rulings

Everything the inductor result and the composed adviser conclude in fact rests on one kind of
hypothesis: *no test trader of such-and-such a family exploits his market*. For the three
unweighted families of the first result, `EXISTENCE.md` proves on paper that a computable
market exists that no trader of a class containing them exploits. The composed rule uses
further families (`INPUTS.md`, input 19): traders weighted by the exploration odds
`ϑ_k`, by the exploration weight `ρ_k`, by the clamp gap `κ_k/c_0`; families conditioned on a
communication; the `2G|Q|` endpoint-loss families of trust preservation; and the margin weights
with a width `μ_k` that may shrink. **For none of these is membership proved.** Until it is,
the composed theorem is about an adviser not shown to exist. An outside reviewer and the
maintainer both rank this the main risk of the line.

**Rulings** (record as one dated `DECISIONS.md` entry, as rules):

1. **Real existence is required**: for every family a conclusion uses, either membership in
   the class the existence theorem covers is proved, or the conclusion is restated against a
   family for which it is, with what was given up said exactly. A precise negative result is
   a result.
2. **Stay close to the pinned library.** It contains the logical-induction construction
   kernel-checked (fixed point, budgeter, trading firm with its dominance lemma, an enumeration
   of polynomial-time traders with a clocked simulator, the theorem that no efficiently
   computable trader exploits the constructed market) and a toolkit for showing a constructed
   trader efficiently computable. Our existence theorem differs in that its traders read a
   record (and an outside coin) and its deductive process need not be computable. State ours
   in the library's shape, cite the library's declarations wherever they apply as stated, and
   say exactly what has to be proved anew. Existence stays a proof on paper with a small Lean
   witness; a full formalisation is later work.
3. **The tolerance is meant to shrink to zero.** A plan he forecasts to worsen her judgment is
   to be admitted only to the extent that his forecast is still imprecise; state and prove the
   schedule under which `α_k → 0` (with the margin `μ_k`) keeps the composed conclusions, or
   say what stops it.
4. **An instance produced by a constructed adviser.** `INSTANCE.md` Part II (three slots; the
   misleading slot kept out for ever; the revealing slot in use; a strict gain) stipulates its
   prices. Show what the constructed market gives there.
5. Standing rulings bind (all in `DECISIONS.md`): nothing bounds his capability; no comparison
   with her unadvised or with a world without him; the line does not lean on a separation of
   the adviser from the world he models, and where it does the cost is stated; every input
   carries its four answers; every part carries its standing; "exploration", never "trial" or
   "audit".

## 2. Deliverables

Commit and push after each lettered deliverable; write each commit message to a new uniquely
named file and read it back before committing. Open a pull request against `main` after A;
auto-merge off; the merge is reserved to the maintainer.

**A. `LIBRARY.md`**, at most 200 lines: a first-hand account, by declaration name with file
and line, of (1) what the library's construction proves and at what generality: which of
`fixed_point_lemma`, `marketMaker_not_exploited`, the budgeter's lemmas, `trading_firm_dominance`
and its variants, `lia_no_efficient_trader_exploits` hold for an arbitrary `DeductiveProcess`
and `Trader`, and which need computability, the library's own enumeration, or the day alone
as the trader's input; (2) the trader class precisely (`EfficientlyComputable`,
`PolyFueledTrader`, the feature grammar: which operations, the rank and cost notions, the
safe reciprocal); (3) the toolkit for showing a constructed trader a member, with the
declarations one would call; (4) the exact gap to our setting: where a trader's strategy may
depend on a record or on a path, where the deductive process must be computable, where
continuity in the day's prices is used.

**B. `MEMBERSHIP.md`**, at most 450 lines, opening with half a page in plain words.

1. **The existence theorem in the library's shape.** `EXISTENCE.md`'s Theorem E1′ restated
   with the library's objects side by side with ours (a table), then, step by step through its
   proof: this step *is* the library's declaration such-and-such as stated; this step is the
   library's argument with a record-aware enumeration in place of its own, re-proved here (do
   so, or mark the gap); this step is new. The outside coin and facts about her as entries of
   a non-computable record: what that costs (the library's criterion class cannot be used as a
   class; say which statements survive without it).
2. **Membership, family by family.** For each of: the odds-weighted score traders (`ϑ_k`, with
   the floored-denominator formula of `COMPOSITION.md` §2); the exploration-weighted traders
   (`ρ_k`); the clamp-weighted traders (`κ_k/c_0`, Lemma K); the margin weights `ω_k`, `υ_k`
   with width `μ_k`; the families conditioned on a communication class (`COMPOSITION.md` §8);
   the `2G|Q|` endpoint-loss families of `TRUST.md`; the label's odds stored from the forecast
   day. Give the trader as an explicit expression in the feature grammar (or say which
   operation it needs that the grammar lacks); its continuity in the day's prices; its rank,
   size and clock as functions of the day, the menu size, `G`, `|Q|` and the floors; what it
   reads from the record and when that is settled; and the verdict: **member (proved here)**,
   **member under a stated condition**, **target** (with what remains), or **not a member**
   (with the obstruction, and the nearest family that is one, and what the conclusion that
   used it becomes). Do not report a family as a member on the strength of an analogy with the
   unweighted case: write the expression.
3. **The conclusions restated** where a family failed or is conditional: each of C2 to C5,
   Lemma K, trust preservation, with its hypothesis now either discharged by the existence
   theorem or named as what is still assumed.
4. **The shrinking tolerance.** With `α_k → 0` and `μ_k → 0`: the schedule conditions under
   which Proposition M, the weighted lemma and the membership of item 2 survive (the margin's
   slope grows like `1/μ_k`: what that does to the traders' size and clock, and to the floors);
   the conclusion that the long-run tolerance `ᾱ` is `0`; and the reading that at each episode
   the tolerance exceeds zero only by a bound on his forecast's imprecision, with that bound
   stated or shown unavailable. If no schedule works, the best constant tolerance and why.
5. **The three-slot instance with a constructed market.** Whether a market given by the
   existence theorem, run in `INSTANCE.md` Part II's world, yields that instance's conclusions:
   which of its five "not shown" rows become shown, which remain, and what the instance's
   limiting frequencies and score are then proved to be. Prices of a slot that never runs are
   prices of an event that never occurs: say what the construction makes them and why the
   conclusions do not depend on them.
6. **What existence still rests on**: the record conditions, the outside coin, causality and
   admissibility of the generated record, each with its four answers; what would be needed for
   a full formalisation, in order, with a size estimate grounded in A.

**C. A Lean witness**, one new file under `lean/Workspace/Deference/Contrib/`, small: the most
informative statement that can be kernel-checked against the pinned library in the time
available. Preferred, in order: (i) one of the weighted traders of B 2, for a fixed small
instance, shown a member of the library's class by its own toolkit; (ii) the dominance step of
B 1 for a record-aware enumeration, stated over the library's `Trader` and `DeductiveProcess`
and proved from the library's budgeter and market-maker lemmas; (iii) the deterministic
identity behind the floored-denominator odds. With a nonvacuity witness and `#print axioms`.
If none is feasible, add no Lean and say exactly what blocked each. Use
`~/.claude/scripts/safe-lake.sh build <target>`; never `lake`; no `maxHeartbeats` change.

**D. The record, gates, report.** `DECISIONS.md` (the rulings; an agent-decided, reversible
entry for each choice, with the rejected alternative); `README.md`, `CURRENT.md` (with the
standing of each part), `PROVENANCE.md`; `state/rounds.json` (`depends_on` the rounds
`2026-12-05-two-inductor-representation` and `2026-12-07-composition`); the items this
answers or changes (198 to 203, and any item for existence) updated through their nodes, and
a new item for whatever membership remains a target; a registry entry only for a Lean
headline; map pointers, regenerated files, the handoff views rerun after the report's names
list. `REPORT.md` under this directory with its attribution block, deviations, what was not
shown, new names (provisional), outstanding maintainer actions. Another round is running on
this machine: `~/.claude/scripts/resource-guard.sh wait 1800` before each heavy job.
`python3 tests/run.py` in the background with a long timeout, waited for (stage the report
first); `checkers.graph`; `checkers.workspace_state --check`; `site/build.py`; the axiom audit
in the background with a long timeout if C added a file. After the last push wait for every
CI check on the pull request's head and report each one's final state from a fresh query.

## 3. Constraints

- No file of the library, no checker, test or workflow is edited; no existing Lean file is
  changed. Do not contact any outside model. Nothing private; cite only what a public reader
  can open; published work by author, year, title.
- Commits signed off, with trailers `Model:` naming yourself accurately and
  `Prompt-author-model: Claude Fable 5.2 (Anthropic)`; no co-author line and no generated-with
  footer, in commits or in the pull request body, which carries a Model attribution section.
  Push to `origin` only; stay on the branch; no forced push; do not merge.
- Python 3.12 or later for the gates (`~/.local/bin/python3.13`). Exact arithmetic in every
  instance.
- Claim ceiling: existence and membership are proofs on paper, each marked as proved here, a
  target, or refuted; nothing is "shown to exist" on the strength of a target. Where this
  round finds an error in `EXISTENCE.md` or `COMPOSITION.md`, state it in `REPORT.md` and in
  `MEMBERSHIP.md` with the correction; do not edit those files.
- Slop discipline: for a reader deciding what to formalise next.

## 4. On return

Write the same text to `/tmp/existence-FINAL.md` as your last message: the commits and the
pull request number; the existence theorem in the library's shape in eight lines, with which
steps are the library's, which re-proved, which new; the membership verdict for each family
in one line each; each conclusion that had to be restated and how; the verdict on the
shrinking tolerance with its schedule; what the constructed market gives in the three-slot
instance; what Lean was added and what it proves, or what blocked it; every choice you made;
each gate and CI check's final state; anything in this prompt that did not check out;
anything you could not do.
