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
