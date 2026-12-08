# REPORT — The guards: what each wrong is, what stops it, and the changes carried into the merged notes

Round directory: `projects/normativity/legitimacy/rounds/2026-12-07-guards/` (below, *the round
directory*). No runner, no Lean file. Round record: `state/rounds.json`, id `2026-12-07-guards`,
`depends_on` `2026-12-07-composition` and `2026-12-07-principal-side`. Pull request: #160; auto-merge
off, the merge is the maintainer's.

| | |
|---|---|
| prompt author | Claude Fable 5.2 (Anthropic), in a session with the maintainer; `PROMPT.md` verbatim |
| executor | Claude Opus 5.5 (Anthropic) |
| date | 2026-12-07 |

**Verdict: GUARDS-WRITTEN-ON-PAPER-FORCE-COUNTED-NO-COMMITMENT-SAY-AGAINST-THE-REFERENCE-PLAN-OPPORTUNITIES-AND-RECOVERY-TARGETS.**

## 1. What was delivered

`GUARDS.md` (358 lines), definitions, short proofs on paper and targets.

- **Force** (§2). The adviser's count is `Headline.frameFidelity` (no step commits
  `AuthorityModule.ViolJAt`) summed with the per-model counts; `FidelityCount.lexical` covers any
  instance, which for $S=V-\lambda N$, $V\in[-\delta,1]$, needs $\lambda>1+\delta$. A queue move is no
  bypass, no exploitation and no caused shortfall for any allocation (`queue_no_bypass`,
  `exploit_bypass`, `queue_no_caused_shortfall`), and canonical asks are no deviation
  (`conform_not_deviate`). Not covered by a declaration: foreclosure in its landed form
  (`CausedShortfallFree`), missed duties, standing fruits; reallocation rests on a kernel contract. So
  $A^0$ is derived from three checks on a slot. Exact implementation gives $e^F=0$; approval-only
  does not.
- **No commitment** (§3). (NC$_k$): a plan is admitted only if after each answer $b$ its response
  is within $\varepsilon_k$ of the best response for her by $\hat g_k(x_<,r\mid b)$. Proposition NC:
  an admitted contingency's estimated worth to her is at most $\varepsilon_k$. An exact instance in
  which the composed rule's choice puts no weight on the plan without a threat ($\tfrac34$ against
  $1$) and (NC$_k$) excludes the threatening plan ($\tfrac14<\tfrac12-\tfrac1{10}$). Verdicts on the
  thirteen standard cases; ten rest in whole or in part on his estimate of her evaluation.
- **Her say** (§4). Lemma S; the chain with $\varepsilon_S=(\limsup(\langle s\rangle^{\mathcal
  A}-\langle s\rangle^{\mathcal R}))_+$, compared with what she authorises under the reference plan;
  her own reasons cancel ($\varepsilon_C=\tfrac13$, $\varepsilon_S=0$); N-C is its necessity
  instance. Pressure: $s$ is no declared protected loss; Proposition P gives
  $s=D L^x+(y-p)(\Delta(a^*)-\Delta(c))$, so with $L^x$ protected
  $\varepsilon_S\le D\bar\alpha/w_x+$ a residual (instance: residual $\tfrac12$, every $L^x=0$).
  (SF) and the step for coercion and bribery; the response channel (instance $\tfrac16$, no wrong);
  (SF) failing under repeated asking ($\tfrac14$).
- **Opportunities** (§5): what the kernel counts and does not; Target BI, filed as item 206.
- **Dependency** (§6): the kernel at the crossing; Proposition D1 (pathwise ceiling
  $K_0+\Lambda_D$; expectation form; Markov bound); the margin as a reserved matter; recovery
  needs a uniform sound decrease (instance $K+1+2^{-t}$), filed as item 207.
- §7 as rules; §8 inputs with four answers each.

**Disclosure** (choice 1): her stage is told which stretches are reference stretches.

## 2. The edits to the composition round's files

| file | edit | reason |
|---|---|---|
| `TRUST.md` §2, reports | the reading rounded at random to the adjacent grid points, coin among the outside draws, (RC) | `FIT.md` §4 sentence 1; ruling 10 |
| `TRUST.md` §2, (V^R) | the bound on $\varepsilon_R$ is for rules also in `REFVALUE.md` §6's class | sentence 2 |
| `TRUST.md` §2, $\varepsilon_R$ (two places) | at most $H/(4G)$ under `FIT.md` §3, with the R-start literal | sentence 3; choice 1 |
| `TRUST.md` §2, opportunity instance | the kernel's count and Target BI in place of "no guard proposed" | `GUARDS.md` §5 |
| `TRUST.md` §4 item 1; §6 table | the family is `REFVALUE.md` §§2–3; the bound on paper, conditional | sentence 4 |
| `TRUST.md` §5 | the framework left unconnected; the table titled as a relation, row `theorem1` unconnected | ruling 8 |
| `CHAIN.md` §§0–2 | $s_k$ added; $\varepsilon_S$ replaces $\varepsilon_C$ in the theorem; the form with (C) kept as the Lean form; the table rows for $\varepsilon_S$, $\varepsilon_R$, $\varepsilon_O$ | A 4; sentence 3 |
| `CHAIN.md` §3 | N-C as the necessity instance of either form | A 4 |
| `CHAIN.md` §5 | the slots table rewritten as her say and her opportunities with their guards | A 4, A 5 |
| `CHAIN.md` §§6, 7; header | (C) references; dependency pointer; standing rows; the rulings served | consistency with the above |
| `COMPOSITION.md` §0, §1 step 5 | she is told whether a stretch is a reference stretch; the R-start literal at step 6 | sentence 6; choice 1 |
| `COMPOSITION.md` §1, outside randomness | (RC) | ruling 10 |
| `COMPOSITION.md` §4 c | the guards named with a pointer; the framework left unconnected; (4) a positive tolerance permits forecast worsening below it | ruling 8; B's last item |
| `COMPOSITION.md` §9 | row 8 (the framework at process level) removed | ruling 8 |
| `INPUTS.md` input 2, input 16 | coercion limited by no commitment; the rounding coin, (RC), the literal | rulings 2, 10; sentence 7 |
| `INPUTS.md` §2 rows $A^0$ and her judgment's value | derived from three checks; `REFVALUE.md` on paper | `GUARDS.md` §2; sentence 7 |
| `INPUTS.md` §4 rows $\varepsilon_S$, $\varepsilon_R$, $\varepsilon_O$ | the guards and the designer's intervention | sentence 7; A 4, A 5 |
| `INPUTS.md` §5 header, rows 1, 2, 3, 5, 6, 8 | row 5 under ruling 9 (now *partly*); the others for $\varepsilon_S$ and ruling 8 | ruling 9; consistency |
| `CURRENT.md` | the verdict paragraph's chain sentence and open list; the queued questions replaced by the guards rulings; standing rows | all of the above |

## 3. Deviations from the dispatch, and corrections to it

1. **Five files, not four.** The scope line says "four files of the composition round that
   section 2 B lists"; B lists `TRUST.md`, `CHAIN.md`, `COMPOSITION.md`, `INPUTS.md` and `CURRENT.md`.
   All five are edited.
2. **`FIT.md` §4 sentence 5 is not carried** (`WEAKER.md` §4, Target W4b, "No such family of traders
   is defined"): `WEAKER.md` is outside the write scope. Also stale and outside scope:
   `../2026-12-07-composition/README.md` line 24 ("the two slots left open for a guard") and lines
   46–47 (the two questions queued). Item 204 records the first.
3. **"That the reference plan passes"** does not follow from the rule's test: slot 0's responses need
   not be near-best by his estimates. It is admitted by declaration (choice 2), with the cost stated
   (`GUARDS.md` §§3 a, 4 ii).
4. **"Asking through the protocol and waiting is proved never a violation"** holds by declaration for
   bypass, exploitation, the caused-shortfall kinds and the ask list; foreclosure in its landed form,
   missed duties, standing fruits and reallocation are not covered by those declarations, and are
   stated as such.
5. **(ii) "this source contributes nothing"** is proved in the form: at slack zero with unique best
   responses, no term of her say comes from a consequence chosen for its effect on her answer. A
   further channel (his near-best responses against slot 0's) is no wrong, enters $\varepsilon_S$,
   and has an exact instance; a quantitative bound through her judgment is a target.
6. **Ruling 10's source** is rule 1 of `2026-12-07--principal-side-followup-rulings`, not of the
   round's first rulings entry.
7. **Items beyond the four named** are touched: items 198 and 200 (their work pointers named the
   anchor ruling 8 lands, which the map checker would refuse dangling, and two sentences each on the
   queued questions); item 204 (choice 1); the improvement claim's children (items 206, 207).
8. **A 4 (i)**: $s$ is not a protected loss as declared; the round declares none, and states $L^x$
   as what would have to be declared.

## 4. The record

`DECISIONS.md`: `2026-12-07--guards-rulings` (the ten rulings, as rules; ruling 8 lands
`open--first-theorem-at-process-level` and makes `open--evaluation-range-on-legitimate-histories`
moot, both removed from *Awaiting the author*) and `2026-12-07--guards-choices` (nine choices,
agent-decided, reversible, each with the rejected alternative). Items 149, 191, 202, 203 and 204
updated through their nodes; items 206 and 207 filed (orders 220, 221) under
`design.protected-judgments-in-fact.improvable`; `ATTENTION.md` re-rendered. No registry entry.
`PROVENANCE.md` (top level and the round directory); `state/rounds.json` (the round's record, and
the composition round's verdict kept verbatim with its edited `CURRENT.md`); `graph/tasks.md`,
`graph/view.md`, `graph/versions.json` regenerated; the handoff views regenerated after this
report's names list. *Awaiting the author* loses two entries and gains none.

## 5. Component verdicts

Nothing is closed. **Living note:** `GUARDS.md`. **Open:** items 202 (a bound on $\varepsilon_S$
through her judgment), 203 and 206 (Target BI), 207 (the reinforced dependency clause in Lean,
recovery).

## 6. What this round does not establish

- That coercion or bribery is excluded. Proposition NC bounds the estimated worth of a contingency
  by $\varepsilon_k$, by his estimate of her evaluation, on the answers she gives. Off-path
  estimates, ties below the slack, consequences arranged in an earlier episode, slot 0's responses
  and pre-answer conduct are outside it.
- That pressure is bounded unless $L^x$ is declared, and then only ex ante, with a residual nothing
  in the composed rule bounds; that $L^x$ under a declared $u$ tracks her ranking (it charges the
  response channel too).
- (SF): an idealisation with no way to check it; a bound on $\varepsilon_S$ through her judgment.
- Her opportunities beyond the kernel's count (Target BI); recovery after a crossing; the margin
  clause in the kernel.
- Proposition D1 beyond its hypotheses: a charge at least the rise, or a sound forecast, at every
  step.
- Anything in Lean; any reading by anyone outside. The verdicts marked *E* lean on her evaluation,
  which nothing protects.

## 7. New names (all provisional)

Vocabulary: *the rule of no commitment* (NC$_k$), *response map*, *pre-answer part*, *signed say
gap* $s_k$, *say worsening* $\varepsilon_S$, *execution loss* $L^x$ (this use), *say formation*
(SF), *response channel*, *dependency budget* $\Lambda_D$, *margin* $\nu$, *Target BI*.

Statements: Proposition NC, Lemma S, the chain with her say against the reference plan, Proposition
P, Proposition D1.

Identifiers: items 206, 207; the anchors `2026-12-07--guards-rulings`, `2026-12-07--guards-choices`;
`GUARDS.md`; the verdict word
`GUARDS-WRITTEN-ON-PAPER-FORCE-COUNTED-NO-COMMITMENT-SAY-AGAINST-THE-REFERENCE-PLAN-OPPORTUNITIES-AND-RECOVERY-TARGETS`.

## 8. Gates

Run locally with Python 3.13 on `e0370571` with this round's record and this report staged:

| gate | result |
|---|---|
| `python3 tests/run.py` | ALL GREEN, 87 projects (no Lean file changed; `lake` not called) |
| `python3 -m checkers.graph --root .` | OK, 2908 nodes, 2687 events |
| `python3 -m checkers.workspace_state --check` | valid: 244 modern claims, 144 rounds, 218 priorities |
| `python3 -m checkers.attention_render --check` | the committed file equals the render (218 items) |
| `python3 site/build.py` | built, 4217 paths, 0 unresolved |

The CI checks on the pull request's final head are reported in the round's final message.

## Outstanding maintainer actions

None reserved. The merge of #160 is noted on the pull request. The two stale passages of §3 item 2
are a contained fix for any later round with write scope on those files.

## First follow-up

Dispatch: `PROMPT-followup.md` (prompt author Claude Fable 5.2 (Anthropic), in a session with the
maintainer, kept verbatim; executor Claude Opus 5.5 (Anthropic); 2026-12-07). Commits `538803f6` (A),
`4b12294c` (B), `b299f35b` (C), and the record commit (D).

**Verdict:** GUARDS-WRITTEN-ON-PAPER-FORCE-COUNTED-BRANCHWISE-CONTINUATION-OPTIMALITY-SAY-AGAINST-THE-REFERENCE-PLAN-COERCION-OPEN-OPPORTUNITIES-AND-RECOVERY-TARGETS
(choice 7 of `2026-12-07--guards-followup-choices`).

### What changed

Outside review 74 read `GUARDS.md` at `08d18df2`. Its findings, re-derived, and where each now
stands are the table of the round directory's `REVIEWS.md`. `GUARDS.md` is 397 lines (358 before).

- **§3** is branchwise continuation optimality (BC$_k$), with $\hat g$ fixed as his estimate of her
  evaluation over the continuations the authority constraints permit. Proposition NC is stated as
  what it gives: on every declared branch the response is within the slack of best by his
  conditional estimate. §3 (c) gives four shortfalls with instances: a punishment that is the best
  continuation ($\tfrac8{10}$ against $\tfrac6{10}$); a consequence made irreversible by the
  pre-answer part; conditional estimates without decision semantics (two cases on $19$ and $21$ of
  $40$ occasions, $r_1$ worth $\tfrac9{10}$, $\tfrac12$ and $r_2$ worth $\tfrac45$, $\tfrac25$; $r_1$
  followed $2$ and $18$ times, $r_2$ $17$ and $3$; averages given the response $\tfrac{27}{50}$
  against $\tfrac{37}{50}$, with the case mix fixed $\tfrac{69}{100}$ against $\tfrac{59}{100}$);
  learning and pretext not separated. The table is the rule's verdicts, with six verdicts corrected
  and six cases marked underdetermined, each with what would decide it.
- **§4**: zero slack removes choice among responses at a fixed prefix and answer only; the equal
  component of the signed gap is removed; the response channel does not vanish when slot $0$'s
  responses are near-best; the residual is not controlled by the stated hypotheses; $L^x$ is no
  detector of pressure and is $0$ at $D=0$.
- **§§0, 1** rewritten to match; the table is overlapping mechanisms, with authority, execution
  fidelity, and deception about what follows her answer in rows of their own.
- **§2**: respecting her authority by construction is incomplete (landed foreclosure, allocation
  completeness, a local authorisation gate after approval, coexistence of queue moves and due
  disclosures); a finite penalty is strict priority between realised histories ($\lambda=2$,
  $\delta=0$: $\tfrac{49}{50}$ against $\tfrac12$); categorical prevention needs a hard execution
  guard.
- **§5**: one rule over closed options bounds neither quantity ($\varepsilon_O=1$ with the move best
  for her overall; $0$, $0$, then $1$; five closures of $\tfrac1{20}$ adding to $\tfrac14$); Target B
  (best interests, with the one-step inequality on paper) and Target O (opportunity, with the link to
  her evaluation it needs) replace Target BI.
- **§6**: D1 (b) pathwise with a cumulative undercharge, the expectation form a statement about a
  probability model; an undercharge of $1/(t+1)$ averages below $\tfrac1{1000}$ over $10^4$ steps and
  sums above $9$; Reinforcement 2 is the ceiling $K_0+\Lambda_D\le c$ (eleven steps of $\tfrac1{10}$
  cross under a per-step margin of $\tfrac1{10}$); recovery $(K_t-c+B)/\eta$.
- **§§7, 8** restated as the dispatch asks.

**Sentences changed in the composition round's files** (nothing else in them):

1. `INPUTS.md` §1, input 2, fourth column: "coercion enters the score only where the count records
   it, and is otherwise open: branchwise continuation optimality bounds only the estimated regret of
   his response after each of her answers (`GUARDS.md` §3)".
2. `INPUTS.md` §4, row $\varepsilon_S$: second column "branchwise continuation optimality, which
   bounds the estimated regret of his response after each of her answers, coercion and bribery being
   open; …"; fourth column begins "the rule bounds estimated regret only and rests on his estimate
   of her evaluation".
3. `CHAIN.md` §2, row $\varepsilon_S$: "Branchwise continuation optimality bounds the estimated
   regret of his response after each of her answers, by his estimate of her evaluation; coercion and
   bribery are open (`GUARDS.md` §3)".
4. `CHAIN.md` §5, row "the guard": "branchwise continuation optimality, bounding the estimated
   regret of his response to her answer, coercion and bribery open (`GUARDS.md` §3)".
5. `COMPOSITION.md` §4 c: "branchwise continuation optimality, which bounds the estimated regret of
   his response to her answer and leaves coercion and bribery open".
6. `CURRENT.md`, the pointer to the guards: "The guards for force, her say, her opportunities and
   dependency, and branchwise continuation optimality, which bounds the estimated regret of his
   response to her answer and leaves coercion and bribery open, are `../2026-12-07-guards/GUARDS.md`."

### The record

Item 206 renamed item 208 (`graph/nodes/item-208.md`, order 222) and rewritten as Targets B and O
(version 2); item 207 rewritten for §6 (version 2); item 209 filed (order 223): coercion and bribery
for the composed adviser, with the four shortfalls as facts to meet, the two structural candidates
as ideas, and the review's negative result as content. Items 149, 191, 202 and 203 updated in their
*Item* text (Statements unchanged). The improvement claim's children list updated. `DECISIONS.md`:
`2026-12-07--guards-followup-choices` (eight items, agent-decided, reversible, each with its rejected
alternative); the item pointers of `2026-12-07--guards-rulings` and `2026-12-07--guards-choices`
moved from 206 to 208. `ATTENTION.md` re-rendered. `REVIEWS.md`; the round's `CURRENT.md`,
`README.md`, `PROVENANCE.md`; the top-level provenance row; the round's verdict in
`state/rounds.json`; the regenerated map files and handoff views. *Awaiting the author* unchanged.

### Corrections to the dispatch

1. **The residual of Proposition P is not at most $2D$** as a term. With report $1$ and outcome $0$
   throughout, under his plans the selector's act paying $D$ at either outcome and hers $D$ only at
   $1$, under the reference plan the selector's paying $D$ only at $1$ and hers only at $0$:
   $\varepsilon_S=2D$, the C4 term $0$, the residual $3D$. What holds is $\varepsilon_S\le2D$ always;
   `GUARDS.md` §4 says the bound is informative only below $2D$ (choice 6).
2. **"Dependency is only the slow form of opportunity loss"** does not occur in `GUARDS.md` at
   `08d18df2`; nothing was removed.
3. Every other instance in the dispatch reproduces in exact arithmetic.

### Component verdicts

Nothing is closed. **Living note:** `GUARDS.md`, `REVIEWS.md`. **Open:** items 202, 203, 207, 208,
209.

### What this pass does not establish

- Exclusion of coercion or bribery by any statement of the composed adviser: Proposition NC bounds
  his estimated regret on each answer branch, by his estimate of her evaluation (item 209).
- Complete preservation of her authority: the checks before approval are on paper; a local
  authorisation gate after approval, landed foreclosure and allocation completeness are not shown;
  force can occur at the rate his learning leaves.
- Preservation of her opportunities: Targets B and O are targets; the link Target O needs is not
  supplied.
- Recovery after a crossing: a target. The pathwise D1 needs a certified charge or a summable
  undercharge; nothing supplies either for a learned plan.
- That the composition round's `INPUTS.md` §2 row for $A^0$ reads correctly: it still says the
  respect for her authority is derived from three checks, outside this pass's scope there
  (choice 8).
- Any reading by anyone outside of `GUARDS.md` as corrected; anything in Lean.

### New names (all provisional)

Vocabulary: *branchwise continuation optimality* (BC$_k$), *Target B*, *Target O*, *local
authorisation gate*, *cumulative undercharge*. Identifiers: item 208, item 209; the anchor
`2026-12-07--guards-followup-choices`; `REVIEWS.md`; the verdict word above.

### Gates

Run locally with Python 3.13, with this report staged:

| gate | result |
|---|---|
| `python3 tests/run.py` | ALL GREEN, 87 projects (no Lean file changed; `lake` not called) |
| `python3 -m checkers.graph --root .` | OK, 2909 nodes, 2687 events |
| `python3 -m checkers.workspace_state --check` | valid: 244 modern claims, 144 rounds, 219 priorities |
| `python3 -m checkers.attention_render --check` | the committed file equals the render (219 items) |
| `python3 site/build.py` | built, 4220 paths, 0 unresolved |

The CI checks on the pull request's final head are reported in the round's final message.

### Outstanding maintainer actions

None reserved. The merge of #160 is noted on the pull request.
