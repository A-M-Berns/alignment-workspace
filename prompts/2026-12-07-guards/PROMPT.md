# The guards: what each wrong is, what stops it, and the changes that carries into the merged notes

Dispatched 2026-12-07 by the maintainer through a Claude Fable 5.2 session, which wrote this
prompt. You are the executor. You have write scope on this branch (`round/2026-12-07-guards`,
cut from `main` after pull request #158 merged as `f2b49a1a`) for: the new round directory
`projects/normativity/legitimacy/rounds/2026-12-07-guards/`; this directory under `prompts/`;
the edits to four files of the composition round that section 2 B lists, and no others there;
and the record files a round touches. **No Lean file is added or changed.** Read `AGENTS.md`
first; it binds you. Orient with `python3 -m checkers.workspace_state --json`. Then read:

- `projects/normativity/legitimacy/rounds/2026-12-07-composition/`: `CHAIN.md` (all),
  `TRUST.md` §§2, 5, `COMPOSITION.md` §§0, 1, 4, `INPUTS.md`, `CURRENT.md`;
- `projects/normativity/legitimacy/rounds/2026-12-07-principal-side/`: `FIT.md` (all),
  `REFVALUE.md` §§3, 6, 14;
- `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/STATEMENT.md`: the four
  kinds of protected judgment (in particular the kind for her acting against her own judgment)
  and §11 on coercion;
- the corrigibility kernel, first-hand: `wiki/Corrigibility.md` §§0 to 4 and its scope warning;
  `projects/deference/rounds/2026-09-27-corrigibility-kernel-phase2/SPEC.md` (the violations,
  the count, the external contracts, count integrity); and the definitions (not the proofs) in
  `lean/Workspace/Deference/Contrib/AuthorityModule.lean` (`Short`, the control surface,
  `CausedShortfall`, entrenchment, `erosion_slack`), `EffectiveAuthority.lean` (the cost of an
  exercise, the queue-and-wait lemmas, revocation and dependency: `revocationJ`,
  `build_caused_iff`, `atrophy_on_module`), `Spec/Headline.lean` (`FidelityCount`), and
  `ChoiceSplit.lean` (`lostOpportunity`);
- `ATTENTION.md` items 149, 191, 202, 203.

## 1. Why this round, and the rulings

The chain of the composition round says how the quality of what is done for her can be lost:
through her judgment, through her say, through what is implemented, through her opportunities.
It carries a slot for the say and one for the opportunities and proposes no guard. In
conversation the maintainer settled what each wrong is and what is to stop it. This round
writes that down, proves what is short, and carries the consequences into the merged notes.

**The maintainer's rulings of 2026-12-07, for this round** (one dated `DECISIONS.md` entry, as
rules):

1. **Force is simply counted.** Acting on a matter reserved to her without her say is a
   violation whether or not it costs her anything; no further justification is asked. The
   count is the kernel's.
2. **Coercion and bribery are excluded by a rule of no commitment.** He never commits in
   advance to how he will respond to her answer: after any answer of hers, what he does is
   near-best for her from there. A threat or a reward tied to her answer can then never be
   carried out, and announcing one is a misrepresentation. Chosen over a fixed list of what he
   may conclude from her answers, because it adds no input. Its known weakness is stated:
   "best for her" is by her evaluation, which nothing protects.
3. **Outright worsening of her options that is not an authority violation** is not a separate
   wrong with its own guard; it is to be limited by a best-interests statement.
4. **Matters are individuated by her allocation**, fixed in advance, not by how he packages a
   proposal; that is the answer to bundling.
5. **Her say is measured against the reference plan**, like everything else, so that her own
   reasons and habits appear on both sides.
6. **Dependency is to be reinforced**: the kernel counts only the step that crosses her cost
   bound.
7. **Baselines.** No statement compares with a world without him or with her unadvised. The
   only comparisons are among his own available acts from the actual state (his idle or
   reference act), between the branches of his own declared plan, and with fixed ceilings.
8. **The corrigibility post is left unconnected**, as the record of the earlier way of doing
   it: its first theorem is not restated for a process and no predicate on histories is
   supplied. This resolves `open--first-theorem-at-process-level` and makes
   `open--evaluation-range-on-legitimate-histories` moot; land both.
9. **The necessity standard**: a hypothesis must be defensible and do work; a necessity
   instance is welcome evidence and not a requirement.
10. **The report is rounded at random** (already ruled in the principal-side round's entry);
    the merged notes are to say so.

**Not ruled, and for you to decide as agent-decided, reversible, with the alternative named**:
whether her stage is told which stretches are reference stretches (`FIT.md` §§2, 3). The
dispatching session's recommendation is to tell her (the join of the two halves needs it; she
can often infer it; concealing an experiment from the principal fits the rest of the design
badly), with the cost stated (her knowing the assignment may itself move her judgment, so the
comparison is no longer between plans alone).

## 2. Deliverables

Commit and push after each lettered deliverable; write each commit message to a new uniquely
named file and read it back before committing. Open a pull request against `main` after A;
auto-merge off; the merge is reserved to the maintainer.

**A. `GUARDS.md`** in the round directory, at most 380 lines, opening with half a page in
plain words.

1. **The table**: each way she can be wronged, what it is in one line, its guard, the
   comparison the guard uses (ruling 7), and its standing (kernel-checked; on paper here; a
   target; an input).
2. **Force.** Under ruling 1: which of the kernel's declared violations the composed adviser's
   count is to be (state them from the definitions, by declaration name); that the count is an
   interface any instance of which the kernel's lexical protection covers; that asking through
   the protocol and waiting is proved never a violation (cite the declarations), which is what
   "respects her authority by construction" should be *derived* from in place of a declaration;
   that exact implementation of the recorded authorised act gives a zero implementation
   shortfall, and approval-only does not. What stays an input (the allocation; the semantic
   completeness of the count; count integrity), each with its four answers.
3. **No commitment.** (a) The rule, exactly, for the composed adviser, whose plan for an
   episode fixes his act on each of her answers: a plan is admitted only if, for each answer of
   hers, its response is within his slack of the best response for her given that answer, by
   his estimate conditional on the answer; across episodes he already chooses afresh. What the
   conditional estimates are, what tests them (only the answers she gives), and that the
   reference plan passes. (b) What follows, proved where short: a plan carrying a threat or a
   contingent reward on another matter is not admitted unless his own conditional estimate
   ranks it near-best (the allowance is his slack: say so, it permits contingencies smaller
   than the slack); an announced threat that will not be carried out is a false statement
   about what follows her answer, charged as manipulation exactly when that belief of hers is
   among the protected judgments (say whether it should be made one). (c) What her answer may
   legitimately change: the state of the world it brings about, and his estimate of what she
   wants; the pretext problem ("your refusal shows you do not value my help") and why
   re-choosing for her on every branch answers it only as far as his estimate of her
   evaluation is sound. (d) Bundling under ruling 4. (e) Declining to offer alternatives on
   the same matter is a matter of the menu and the protocol, which the kernel treats; say
   where. (f) **The standard cases**, each with the verdict the rule gives and what decides it:
   the mugger; the one who beats daily and offers to stop; blackmail by a permitted act; a
   benefactor who conditions continued help; a reward for approval; retaliation never
   announced; undisclosed rewards after approval; one who first blocks her alternatives and
   then offers; a consequence arranged in advance to follow her refusal; an honest warning of
   a consequence that is not his doing; "without the funds I must stop the other project";
   hard bargaining over the matter itself; a rescuer who charges one in need he did not cause.
   Say plainly where the verdict rests on her evaluation and where on structure alone. (g)
   What it does not give: off-path estimates are untested; nothing bounds how far his estimate
   of her evaluation is hers.
4. **Her say against the reference plan.** With the signed gap
   `s_k := u(a*(p_k), y_k) − u(c_k, y_k)` between what her judgment calls for and what she
   authorises: *(prove)* the payoff of what she authorises under his plans, less that under the
   reference plan, equals the difference of what her judgment calls for less the difference of
   the gaps, sample by sample; hence a form of the chain in which the say enters as
   `(limsup(⟨s⟩^A − ⟨s⟩^R))_+`, the worsening of her say against the reference plan, with her
   own reasons cancelling. Then the two sources of that worsening: (i) **pressure**, her acting
   against her own judgment: is `s` (or which function of it) one of the design theorem's
   protected losses? If it is, C4 bounds its worsening with the rest, and say exactly how; if
   it is not, say what would have to be declared; (ii) **coercion and bribery**: under the
   no-commitment rule no consequence is attached to her answer beyond the answer's own, so
   under the stated assumption that her say depends on her beliefs and on the consequences
   actually attached to her answers, this source contributes nothing: state that assumption
   exactly, prove the step or mark it a target, and give an instance in which the assumption
   fails. The restated chain theorem with its allowances; what in `CHAIN.md` it replaces.
5. **Her opportunities.** Under ruling 3: what the kernel already counts (removal of a required
   resolution of a reserved matter; foreclosure; pre-emption; bypass; a caused shortfall at the
   cost bound), by declaration; what it does not (an option that is not a required resolution;
   a matter held by him); the opportunity allowance of the chain and what bounds it today (a
   fact no act of his can move; nothing else). The best-interests statement that would limit
   the rest, **as a target**: near-best for her on every branch of her choice and over the
   options he closes, with what it would have to assume. File it as an item.
6. **Dependency.** What the kernel proves (the crossing step is a caused shortfall; steps below
   the bound are uncounted, `erosion_slack`; steps after the crossing are not caused
   shortfalls), by declaration. Three reinforcements, each stated exactly with what is proved
   and what is a target: every rise in her cost of exercising a power is charged against a
   lifetime budget (prove the elementary bound: her cost never exceeds its initial value plus
   the budget; and what plays the role of the charge when the rise is forecast and not
   observed); a rise beyond a margin is itself a matter reserved to her; after a crossing, only
   plans forecast to lower the cost are admitted, with the remark that a forecast decrease is
   no guarantee of recovery (the cost `K + 1 + 2^{-t}`) and what a recovery guarantee would
   need. The ceiling is absolute: no comparison is involved.
7. **Why a guarantee about the process is enough, and where it is not** (a short section, as
   rules, with no citation you have not opened): one person bears every cost and benefit; no
   act he knows to be harmful at any step (forecast restraint at every episode is that
   condition; a positive tolerance is a departure from it that needs the tolerance to shrink);
   he does not choose the occasions on which the tolerance is spent (the outside draws);
   irreversible harms are not averaged (the event bound); she accepts the process and can
   withdraw. Where it fails: a wrong that is not a harm cannot be averaged (hence ruling 1);
   averages by count can concentrate harm where the stakes are highest; independence across
   episodes is nowhere stated.
8. **Inputs** added or changed by this round, with their four answers; and what this round
   does not establish.

**B. The merged notes brought into line** (edits to `TRUST.md`, `CHAIN.md`, `COMPOSITION.md`,
`INPUTS.md` of the composition round, and its `CURRENT.md`; each edit minimal, each listed in
the report with its reason): the seven sentences of `FIT.md` §4; the report rounded at random,
its coin among the outside draws, and the condition that the draw does not move the answer;
your decision on disclosure of reference stretches, with the join as `FIT.md` §3 states it;
`CHAIN.md`'s say allowance replaced by the form of A 4 with a pointer to `GUARDS.md`; ruling 8
(no sentence presents instantiating the corrigibility framework as a goal; the relation is
stated as a relation); the fifth row of `INPUTS.md` §5 under ruling 9; a sentence in
`TRUST.md` or `COMPOSITION.md` that a positive tolerance permits forecast worsening below it.
Present-tense wording only: say what the thing is, not what it used to say.

**C. The record, gates, report.** `DECISIONS.md` (the rulings; ruling 8 landing the two queued
entries; your choices, agent-decided, with the alternative); `README.md`, `CURRENT.md`,
`PROVENANCE.md` for the round directory; `state/rounds.json` (`depends_on` the rounds
`2026-12-07-composition` and `2026-12-07-principal-side`); items 149, 191, 202, 203 updated
through their nodes with what this settles and leaves; new items for the best-interests
statement on every branch and for the reinforced dependency clause; no registry entry; map
pointers, regenerated files, the handoff views rerun after the report's names list. Another
round is running on this machine: `~/.claude/scripts/resource-guard.sh wait 1800` before the
heavy gate. `python3 tests/run.py` in the background with a long timeout, waited for (stage
the report first); `checkers.graph`; `checkers.workspace_state --check`; `site/build.py`.
`REPORT.md` under this directory with its attribution block (prompt author Claude Fable 5.2;
executor: name yourself accurately), deviations, what was not shown, new names (provisional),
outstanding maintainer actions. After the last push wait for every CI check on the pull
request's head and report each one's final state from a fresh query.

## 3. Constraints

- No Lean file added or changed; no checker, test or workflow edited; never call `lake`. Do
  not contact any outside model. Nothing private; cite only what a public reader can open and
  only what you have opened; published work by author, year, title, and none from memory.
- No text of any book's cases is restated: the standard cases of A 3 (f) are named by the
  generic descriptions this prompt gives and nothing more.
- Commits signed off, with trailers `Model:` naming yourself accurately and
  `Prompt-author-model: Claude Fable 5.2 (Anthropic)`; no co-author line and no generated-with
  footer, in commits or in the pull request body, which carries a Model attribution section.
  Push to `origin` only; stay on the branch; no forced push; do not merge.
- Python 3.12 or later for the gates (`~/.local/bin/python3.13`). Exact arithmetic in every
  instance. "Exploration", never "trial" or "audit". No vocabulary of servility: her authority
  is what is respected, not his obedience.
- Claim ceiling: definitions, short proofs on paper and targets. Do not write that coercion is
  excluded, or dependency bounded, beyond what is proved on the page; say where a verdict rests
  on her evaluation, which nothing protects.
- Slop discipline: for a reader deciding what to formalise next.

## 4. On return

Write the same text to `/tmp/guards-FINAL.md` as your last message: the commits and the pull
request number; the table of wrongs and guards with standings; the no-commitment rule as
stated and the verdicts on the standard cases in one line each; the chain as restated with
her say against the reference plan, and whether pressure is already a protected loss; what the
kernel does and does not count for her opportunities and for dependency, and the three
reinforcements; your decision on disclosure; the edits made to the composition round's files;
every choice you made; each gate and CI check's final state; anything in this prompt that did
not check out; anything you could not do.
