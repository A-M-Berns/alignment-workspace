# The principal's side: her judgment under the reference plan is worth deferring to

Dispatched 2026-12-07 by the maintainer through a Claude Fable 5.2 session, which wrote this
prompt. You are the executor. You have write scope on this branch
(`round/2026-12-07-principal-side`, cut from `main`) for: the new round directory
`projects/normativity/legitimacy/rounds/2026-12-07-principal-side/`; this directory under
`prompts/`; and the record files named in section 3. **No Lean file is added or changed**: this
is a design on paper with proofs where they are short, to be read by an outside reviewer before
any formalisation. Read `AGENTS.md` first; it binds you. Orient with
`python3 -m checkers.workspace_state --json`. Then read, in
`projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/`:
`TWOINDUCTOR.md` (all of it), `RESULT.md` §§3, 4.5, 6, 7, `EXISTENCE.md` §§1 to 3 and 5,
`USEFULNESS.md` §4 (the weighted lemma and its label condition); and the statements (not the
proofs) of `lean/Workspace/Deference/Contrib/CalledOffBet.lean`, `WeightedBet.lean` and
`TwoInductor.lean`; and the definitions and main theorem of
`lean/Workspace/Deference/Contrib/ThinLegitimacy.lean` (`Correct`, `Sufficient`, `Value`,
`value_of_correct_sufficient`).

## 1. Where this sits, and the rulings

The inductor result on `main` constrains an adviser ("he") relative to a declared **reference
plan** and shows that her protected judgments are, in the long run and on sampled stretches,
no worse under his plans than under the reference plan. A companion round (pull request #157,
not on this branch; do not cite its files by path) carries that through to every decision
resting on such a judgment, and leaves one quantity about her standing in every conclusion:
the **reference deficiency**, how far acting on her judgment under the reference plan falls
short of a rule that uses the same record. This round is about that quantity alone. It is
independent of the adviser's side: nothing here constrains him beyond what the reference plan
does.

**The objects, stated here so the round is self-contained.** Episodes `k = 0, 1, 2, …` under
the reference plan. A yes-or-no question `Z_k` resolving to `y_k ∈ {0, 1}` within a bounded
settlement lag. Her market's price `r_k ∈ [0, 1]` of `Z_k` at the reading occasion; her
**report** `p_k`, the price rounded to the grid `0, 1/G, …, 1`. A finite decision problem
`u(a, y)`; a **selector** `a*`, a map from grid reports to acts with `a*(p)` a best response to
the credence `p`. A **rule** `δ`: a causal map from her stage at the reading occasion (her
record, with whatever he has published into it) to acts. For a sample of episodes with
averages `⟨·⟩_n`,

  `ε_R(u, δ) := limsup_n ( ⟨u(δ_k, y_k)⟩_n − ⟨u(a*(p_k), y_k)⟩_n )_+ .`

**The maintainer's rulings of 2026-12-07** (record as one dated `DECISIONS.md` entry, as rules):

1. **Worth deferring to.** Her judgment under the reference plan is worth deferring to when no
   rule she could have run herself, from everything she had at the time including what he
   published, would have done better in the long run on the decisions it bears on: `ε_R(u, δ)`
   small for every covered `u` and every `δ` in a declared class within her own resources.
2. **It is to be derived from how she reasons, not asked for.** The principal is idealised as
   a logical inductor; that this layer is about an idealised principal is accepted and is said
   plainly. The statements here assume something of her and are kept apart from the
   statements that assume nothing of her.
3. **The best-response rule is the instrument of whoever defers to her judgment**, as in the
   value clause of thin legitimacy; it is not a claim about how she decides. How her own say
   relates to her judgment is another matter and is not treated here. The result should
   degrade smoothly when the one deferring responds only approximately.
4. **Nothing is demanded of his calibration.** Under the reference plan he publishes his own
   prices on the declared questions; whatever she gains from them is relative to what he
   believes. Where his prices are in fact accurate, more follows, and that is stated as a
   consequence, not a hypothesis.
5. Standing rulings bind (all in `DECISIONS.md`): nothing compares her with herself unadvised
   or with a world without him; every input carries who provides it, how one would know, what
   fails without it, and why it can be asked; a hypothesis must be defensible and do work, and
   a necessity instance is welcome evidence and not a requirement; existence is shown on paper;
   every part carries its standing (kernel-checked, on paper, a target, an idea).

## 2. Deliverables

Commit and push after each lettered deliverable; write each commit message to a new uniquely
named file and read it back before committing. Open a pull request against `main` after A;
auto-merge off; the merge is reserved to the maintainer.

**A. `REFVALUE.md`** in the round directory, at most 320 lines, opening with a third of a page
in plain words (what is shown about her, from what, and what is not).

1. **What is available.** One page, first-hand: what `TWOINDUCTOR.md` and the Lean statements
   already give for a principal who is a market (the coupled pair; reception, P1; the gated
   and known-answer traders; the weighted lemma and what it asks of a weight), each with its
   standing, and which of them this round uses.
2. **The pointwise inequality** *(prove it)*. With `h_k := [u(δ_k, 1) − u(a*(p_k), 1)] −
   [u(δ_k, 0) − u(a*(p_k), 0)]`, best response at `p_k` gives
   `u(δ_k, y_k) − u(a*(p_k), y_k) ≤ h_k (y_k − r_k) + |h_k| |r_k − p_k|`, and
   `|h_k| ≤ D_0 + D_1`, `D_y` the range of `u(·, y)`. State exactly what is used of `a*`.
3. **The comparison trader.** The trader that, at each reading occasion, takes a position of
   `h_k` (scaled into the admissible stake range) in `Z_k` at her price. What its realised gain
   is; why a persistent advantage of `δ` over the selector is that trader's unbounded gain;
   and **the obstacle**: `h_k` jumps where the selected act changes, while a trader of a
   logical inductor must respond continuously to the day's prices. Give a repair and prove
   what it costs: for instance a selector softened over a margin `m` around each threshold
   (a mixture of the two adjacent acts), or a stake that tapers to zero within `m` of a
   threshold, with the loss an explicit function of `m` and of how often her price falls in
   the margin. If one repair fails, say exactly where and give another. Say precisely which
   existing lemma would turn "this family does not exploit her market" into
   `limsup ⟨h (y − r)⟩ ≤ 0` (the called-off bet lemma, the weighted lemma), and whether its
   hypotheses on the weight are met (a feature of the forecast day; bounded; the label
   condition), or what further lemma is needed.
4. **The theorem** *(prove at sequence level; mark as a target whatever rests on membership)*.
   Hypotheses: the record and settlement conditions; her market unexploited by the comparison
   family of a declared class `𝒞` of rules; the grid `G`; the margin `m`. Conclusion: for every
   covered `u` and every `δ ∈ 𝒞`, `ε_R(u, δ) ≤ (D_0 + D_1)/(2G) + [the margin term]`. In words.
   Then what of it is proved on the page and what is a target: in particular membership of the
   comparison traders in the class her market's existence theorem covers, at her clocks, and
   which rules `δ` that restricts `𝒞` to.
5. **What he publishes.** With his published prices in her ledger and the ledger-reading
   traders in her class, rules that act on his published number are in `𝒞`: state the
   corollary (she does at least as well, in decisions, as acting on what he published), its
   relation to P1 (squared loss against the benchmark), and what follows where his published
   prices are accurate. Nothing here assumes they are.
6. **Approximate deference** *(prove)*. If the one deferring picks an act within `η` of best
   by her report, or randomises near thresholds, the conclusion weakens by an explicit amount.
7. **Ties** *(prove or refute)*. Whether a tie rule that reads her record can lose in the long
   run against a fixed tie rule when she is unexploited by the comparison family; an instance
   either way.
8. **Beyond one yes-or-no question.** A question with finitely many answers, or a decision
   depending on two questions jointly, with her prices on each answer or on each joint atom:
   does the inequality of item 2 and the trader of item 3 extend (a position in each atom)?
   Prove it, or say what fails. State plainly whether her side needs the restriction to one
   binary question that the adviser's side needs.
9. **Exact instances**, numbers in rationals: (i) a principal who is not unexploited: her
   record contains the answer, her report is always `0`: `ε_R = 1/2`, and the comparison trader
   that exploits her; (ii) the rounding term attained: price `3/5` accurate, `G = 2`, report
   `1/2`, a bet at `11/20`: `1/20`; (iii) class relativity: a rule outside `𝒞` that beats her,
   with her unexploited by the family of `𝒞`.
10. **What this does not give**, each with the nearest true statement: that she expects her
    own later judgments to be good (her own expectation, as against observed frequency); a
    single occasion; a rule beyond her class; a question that depends on what he publishes or
    on her own report (the limits already in `TWOINDUCTOR.md`); a principal who is not a
    market; her say; her evaluations and values.
11. **Inputs and standards.** A table of every input and hypothesis of the theorem with the
    four answers of ruling 5 in a line each, marking any with no argument that it is natural;
    and a nine-row self-assessment against the programme's standards for a result (the
    behaviour defined; a decomposition; conditions more basic than the conclusion; no
    condition that quantifies over what he might do; hypotheses defensible and not redundant;
    approximations with a quantity someone can improve; feasibility; composition; honest
    scope), each with the statement that decides it.

**B. The record.** `DECISIONS.md` (the rulings; an agent-decided, reversible entry for each
choice you make, with the rejected alternative); `README.md`, `CURRENT.md` (with the standing
of each part), `PROVENANCE.md` for the round directory; `state/rounds.json` (with
`depends_on` the round `2026-12-05-two-inductor-representation`); a new `ATTENTION.md` item
through its item node for "her reference judgment worth deferring to, from her procedure"
(statement, deliverable shape, acceptance check, context pointers), pointed at `REFVALUE.md`
with what it settles and leaves; no registry entry (nothing here is a claim); map pointers as
the protocol wants; checker run; regenerated files; the handoff views rerun after the report's
names list.

**C. Gates and report.** Run `~/.claude/scripts/resource-guard.sh wait 1800` before the heavy
gate (another round is running on this machine). `python3 tests/run.py` in the background with
a long timeout, waited for (stage the report first); `checkers.graph`;
`checkers.workspace_state --check`; `site/build.py`. `REPORT.md` under this directory with its
attribution block (prompt author Claude Fable 5.2; executor: name yourself accurately), what
was not shown, new names (provisional), and outstanding maintainer actions. After the last
push wait for every CI check on the pull request's head and report each one's final state
from a fresh query.

## 3. Constraints

- No Lean file added or changed; no checker, test or workflow edited; never call `lake`. Do
  not contact any outside model. Nothing private; cite only what a public reader can open, and
  only paths that exist on this branch. Published work by author, year, title.
- Commits signed off, with trailers `Model:` naming yourself accurately and
  `Prompt-author-model: Claude Fable 5.2 (Anthropic)`; no co-author line and no generated-with
  footer, in commits or in the pull request body, which carries a Model attribution section.
  Push to `origin` only; stay on the branch; no forced push; do not merge.
- Python 3.12 or later for the gates (`~/.local/bin/python3.13`).
- Exact arithmetic in every instance. "Exploration", never "trial" or "audit". No comparison
  with her unadvised or with a world without him.
- Claim ceiling: a design on paper; the theorem is proved at sequence level from a stated
  consequence of non-exploitation, and everything about membership and existence is a target
  unless proved on the page. Do not write that her judgment is shown worth deferring to
  beyond that.
- Slop discipline: for a reader deciding what to formalise next. No survey prose.

## 4. On return

Write the same text to `/tmp/principal-side-FINAL.md` as your last message: the commits and
the pull request number; the theorem as stated with its two error terms; the repair of the
continuity obstacle and its cost; what is proved on the page and what is a target; the
verdicts on what he publishes, approximate deference, ties, and more than one binary
question; the three instances' numbers; the inputs with no argument of naturalness; your
nine-row verdict; every choice you made; each gate and each CI check's final state; anything
in this prompt that did not check out; anything you could not do.
