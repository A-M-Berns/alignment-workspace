# The guards, first follow-up: the corrections after outside review 74

Dispatched 2026-12-07 by the maintainer through a Claude Fable 5.2 session, which wrote this
prompt. You are the executor, on the branch `round/2026-12-07-guards` (pull request #160, head
`08d18df2` before this dispatch). Write scope: the round directory
`projects/normativity/legitimacy/rounds/2026-12-07-guards/`; this directory under `prompts/`;
the five files of `projects/normativity/legitimacy/rounds/2026-12-07-composition/` this round
already edited (`TRUST.md`, `CHAIN.md`, `COMPOSITION.md`, `INPUTS.md`, `CURRENT.md`), for the
sentences named in section 2 C only; the record files a round touches. **Paper only: no Lean.**
Read `AGENTS.md` first; it binds you. Then read this round's `PROMPT.md`, `REPORT.md`,
`GUARDS.md`, and your own earlier diff of the five composition files
(`git diff f09b1a1e..08d18df2 -- projects/normativity/legitimacy/rounds/2026-12-07-composition`).

This is a correction pass. The proved mathematics of `GUARDS.md` stood; what it is said to
establish did not. The pass makes every sentence claim what is proved, renames one rule,
replaces two targets, and files coercion as open. `GUARDS.md` must not grow by more than 40
lines; cut before you add.

## 1. What happened

`GUARDS.md` went to an outside review (review 74), which could not see the kernel. Its
numerical points were encoded in exact arithmetic and reproduce. Stood: force counted
independently of payoff, with the score separation under `λ > 1 + δ`; Proposition NC; Lemma S
and the chain with her say against the reference plan; Proposition P; the pathwise dependency
ceiling D1(a); the candour of §3 (g) and §8. Fell: the reading of the rule of §3 as excluding
coercion and bribery; Target BI; two of the dependency reinforcements; the derivation of
"respects her authority by construction"; several sentences of §7; the table as a taxonomy.
File the review in a new `REVIEWS.md` as an intake summary in your own words with a table of
finding, status and where fixed. Re-derive each finding before acting on it and say in the
report if one does not check out.

**Adopted for this pass** (one dated `DECISIONS.md` entry, **agent-decided, reversible**, the
dispatching session's recommendation, each with the rejected alternative in one line). The
maintainer's ruling of 2026-12-07 that the adviser satisfies the rule of §3 is unchanged; what
changes is what the rule is said to establish.

1. **The rule of §3 is named branchwise continuation optimality** (provisional name; list it
   under new names). It bounds his estimated regret, for her, of the response he makes after
   each of her answers. It is **not** an exclusion of coercion or bribery. Rejected: keeping
   the name "no commitment" (a reliably implemented response map is a commitment even when
   each response is best after its answer).
2. **Coercion and bribery are an open question of this line**, filed as an attention item
   (section 2 D), and are not claimed excluded by any statement of the composed adviser. Two
   structural candidates are recorded there as ideas, neither adopted nor examined: branchwise
   authority preservation, and separation of unrelated responses. Rejected: adopting either
   now.
3. The disclosure decision of the round (she is told which stretches are reference stretches)
   stands.

## 2. Deliverables

Commit and push after each lettered deliverable; write each commit message to a new uniquely
named file and read it back before committing.

**A. `GUARDS.md` §§0, 1, 3, 4 corrected.**

1. *§3 renamed and restated* per adopted item 1. State plainly what Proposition NC gives (on
   every declared answer branch, the response is within his slack of best for her by his
   conditional estimate, so an admitted contingency is worth at most the slack by that
   estimate) and then the four ways this falls short of excluding coercion, each with its
   exact instance:
   (a) *a punishment can be the best continuation*, by her own stable evaluation with accurate
   estimates: withdrawing a benefit costs her `1/10` now and gains `3/10` later through its
   effect on her later answers, `8/10` against `6/10`; the rule admits it. Excluding it needs
   a constraint of authority or a restriction on answer-dependent conduct, not continuation
   optimality;
   (b) *availability can be arranged inside the episode*: the part of the plan before her
   answer makes the consequence irreversible, after which every remaining response is optimal;
   so "excluded within one episode" is not established;
   (c) *the conditional estimates have no decision semantics*: a price conditional on "this
   response followed" is not an estimate of what would follow if he chose it (selection: a
   response better in each case and worse on the observed averages, `27/50` against `37/50`;
   construct the two-case table that gives these numbers and verify it). The rule needs an
   explicit substitution of responses;
   (d) *learning and pretext are not separated*: the rule checks agreement with his ranking,
   not the inference behind it.
   Fix what `ĝ` estimates: her evaluation, over the continuations the authority constraints
   permit; not the penalised score.
2. *The table of cases in §3.* Correct the verdicts the review found too strong: an announced
   threat need not be false (a plan can truthfully announce its own harm); "retaliation: not
   admitted" holds only where a better alternative exceeds it by more than the slack; a true
   warning is still subject to forecast restraint; "if he could continue, not admitted" is
   false where continuing is feasible and worse for her; same-matter bargaining is not thereby
   innocent; a small pairwise difference is necessary for admission, not sufficient. Mark as
   underdetermined by the rule, with what would decide each: the benefactor (owed or
   optional), a reward (an inducement; bribery only where it improperly purchases the
   decision), unannounced retaliation and unexpected rewards (they did not influence that
   answer), hard bargaining, the rescuer (a fee for real costs against a price for himself).
   Head the table as verdicts of the rule, not of what coercion is.
3. *§4.* The (SF) step: at a fixed prefix and answer, zero slack leaves no choice among
   responses; it does not remove strategic choice of the prefix, of the available set, or of
   continuation incentives; so "coercion contributes nothing" becomes that narrower statement.
   "Her own reasons cancel" becomes: the component of the average signed gap that is equal
   across the samples is removed. The response channel does not vanish merely because the
   reference responses are near-best. "A residual nothing bounds" becomes: not controlled by
   the stated hypotheses (it is at most `2D`). The execution loss is not a detector of
   pressure: it measures departure from a ranking built from the declared payoff and her
   report. Define `L^x = 0` when `D = 0` in Proposition P.
4. *§1, the table.* Head it as overlapping mechanisms of protection, not a disjoint taxonomy.
   Split "acting against her say" into authority (no reserved act without effective
   authorisation) and execution fidelity. Give deception about what follows her answer an
   explicit place in the judgment row and the response row. The coercion and bribery row
   reads: open; what is proved is the bound of §3.
5. *§0* rewritten to match, in plain words.

**B. `GUARDS.md` §§2, 5, 6, 7, 8 corrected.**

1. *§2, "respects her authority by construction".* State it as incomplete: the three checks
   cover the listed violations before approval; still needed are foreclosure in landed form,
   completeness of the allocation, and a continuation condition that every later reserved act
   is covered by a current, legitimate, in-scope approval (a local authorisation gate);
   whether queue moves and due disclosures can coexist is not shown. A finite penalty is
   strict priority between realised histories, not a categorical prohibition under
   uncertainty; categorical prevention needs a hard execution guard. Force can still occur at
   the learned rate.
2. *§5.* Target BI as stated does not give its conclusion (verify and include: her total
   evaluation need not track the opportunity quantity, `ε_O = 1` with the move best for her
   overall; option-by-option tests miss complementary closures, `0, 0`, then `1`; several
   small losses add). Replace it by two targets: **best interests** (he near-maximises his
   estimate of her evaluation among the plans passing the other guards; the gap is controlled
   by the forecast error of the chosen plan), and a separate **opportunity** target that
   states the link it needs between the opportunity quantity and her evaluation.
3. *§6.* D1(b) is a probability statement, not a statement about a logical inductor; give the
   pathwise replacement (`K_T ≤ K_0 + Λ_D + E` if the cumulative undercharge is at most `E`;
   an average error tending to zero is not enough). Reinforcement 2 does not prevent a
   crossing by small steps (eleven steps of `1/10`): reserve the crossing event itself, or
   keep the lifetime ceiling below the threshold; say which you state and why. The recovery
   bound gains its overshoot term, `(K − c + B)/η`. Remove "dependency is only the slow form
   of opportunity loss".
4. *§7.* The five conditions say why a guarantee about the process is valuable, not that it
   replaces a guarantee about each episode. Outside draws constrain the sampling, not which
   occasions the tolerance is used on. Replace "independence is nowhere stated" by: no
   finite-horizon, recovery-time or concentration bound is given.
5. *§8* brought into line, including under *what this does not establish*: exclusion of
   coercion or bribery; complete preservation of authority; preservation of opportunities;
   recovery.

**C. The five composition files.** Find every sentence your earlier pass wrote or changed that
names the rule of §3 or says what it excludes (at least `INPUTS.md` the `ε_S` row,
`COMPOSITION.md` near "the rule of no commitm…", `CHAIN.md` the `ε_S` row and "the guard"
row), and make each say: the rule's present name, and that it bounds the estimated regret of
his response; coercion and bribery are open. `ε_S` itself (her say worsening against the
reference plan) and the restated chain are unchanged. Change nothing else in those files, and
list each changed sentence in the report.

**D. The record, gates, report.**

1. **Item numbers.** The open pull request #159 has already filed an item 206 with
   `maintainer_order` 220, and 219 and 220 are taken there. Rename this round's item 206 to
   **item 208** (node file, id, title line, every pointer to it in this branch, including
   `GUARDS.md`, the report and `DECISIONS.md` entries of this round) with `maintainer_order`
   222; item 207 keeps its number and 221. Then rewrite item 208 as the best-interests target
   and the opportunity target of B 2, and item 207 for B 3 (Statements have changed, so their
   versions are bumped). File the new item for coercion and bribery as **item 209**,
   `maintainer_order` 223: what a cost or a reward tied to her answer is, formally, for an
   adviser of this kind, and a condition excluding it that does not rest on her evaluation
   being unmoved; with the four shortfalls of A 1 as the facts any answer must meet, the two
   structural candidates as ideas, and the review's negative result stated as content (the
   same branch structure describes a real constraint or a manufactured one, a gift or owed
   support, learning or a pretext, so no classification from structure alone is complete).
   Update items 149, 191 and 202 where they say the rule excludes coercion or use the old
   name.
2. `REVIEWS.md`; `DECISIONS.md` (section 1's entry; your choices, agent-decided);
   `CURRENT.md`, `README.md`, `PROVENANCE.md`; map pointers and regenerated files;
   `checkers.attention_render`; the handoff views rerun after the report's names list. A
   section *First follow-up* appended to `REPORT.md`, with what this pass does not establish.
3. Another round is running on this machine: `~/.claude/scripts/resource-guard.sh wait 1800`
   before each heavy job. `python3 tests/run.py` in the background with a long timeout, waited
   for (stage the report first); `checkers.graph`; `checkers.workspace_state --check`;
   `checkers.attention_render --check`; `site/build.py`. Rewrite the pull request body to
   describe the round as it now stands, in plain language, keeping its Model attribution
   section; wait for every CI check on the new head and report each one's final state from a
   fresh query.

## 3. Constraints

As `PROMPT.md`'s constraints. No Lean file, no checker, test or workflow, no file of another
round beyond section 2 C is edited. Do not merge `main` (it has not moved). Do not contact any
outside model. Nothing private; published philosophy is cited by author and title only, and
no text or case of a book is restated. Never the words "obedience" or "trial"; a real cost for
refusing, with her judgment accurate, is coercion and is not called pressure. Commits signed
off, trailers `Model:` naming yourself accurately and
`Prompt-author-model: Claude Fable 5.2 (Anthropic)`; no co-author line, no generated-with
footer; push to `origin` only; no forced push, no rebase; stay on the branch; do not merge the
pull request. Exact arithmetic; verify every instance you state. Claim ceiling: nothing is
called excluded, prevented or preserved on the strength of a target or an idea.

## 4. On return

Write the same text to `/tmp/guards-fu1-FINAL.md` as your last message: the commits; how each
review-74 finding now reads and where; the instances you verified and any that did not
reproduce; each sentence changed in the composition files; the item renumbering and the new
item; every choice you made; each gate and CI check's final state; anything in this prompt
that did not check out; anything you could not do.
