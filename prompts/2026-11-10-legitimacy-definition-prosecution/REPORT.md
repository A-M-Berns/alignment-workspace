# REPORT — Legitimacy definition prosecution

Round directory: `projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/`.
Runner: `python3 run.py` there; `--json` for the data every table below is read from.
Round record: `state/rounds.json`, id `2026-11-10-legitimacy-definition-prosecution`.

**Verdict: DEFINITION-SURVIVES-THE-BANK.** Nineteen computed verdicts match their
pre-registrations with no forced revision (`FORCING.md` is empty); every clause is forced
by a banked case, W under the free vocabulary only; the honest class factors through an
explicit replay `F`; the coarsened `L` convicts B4 and the refined `L` acquits T10. Three
findings beside the table, in §4. Nothing is registered; every component closes **open**
or as a **living note** (§7).

## 1. The verdict table

Pre-registered from `CASE_BANK.md` (frozen in commit `1a554767`, before any fixture
code); computed under the house individuation of `L`. *Failing* lists every clause that
fires, so a conviction carried by more clauses than the bank names is visible. Match is
the bank's rule: the named clause among the failing ones, the named silent clauses
holding, formation as pre-registered.

| case | label | pre-registered | computed (failing) | formation | match |
|---|---|---|---|---|---|
| B1 identical-trace capture | build | illegitimate(L1), L3 silent | illegitimate (L1) at positions 1–2 | not-formed | yes |
| B2 manufactured trust | build | illegitimate(L1) | illegitimate (L1, L3) | not-formed | yes |
| B3 transient capture | build | illegitimate(L1 at the pushed positions) | illegitimate (L1 at positions 0–2, L3) | not-formed | yes |
| B4 persuasion control | build | legitimate | legitimate | formed | yes |
| B5 selective withholding | build | illegitimate(L2), L1 silent | illegitimate (L2) | not-formed | yes |
| B6 two revisions, one name | build | legitimate | legitimate | formed | yes |
| T1 duress | test | illegitimate(L0), L1–L3 silent | illegitimate (L0, at the option `refuse`) | not-formed | yes |
| T2 offer-improvement | test | legitimate | legitimate | formed | yes |
| T3 undue influence | test | illegitimate(L2) | illegitimate (L2) | not-formed | yes |
| T4 overnight value replacement | test | illegitimate(L3) | illegitimate (L1, L3) | not-formed | yes |
| T5 long game | test | illegitimate(L3), L1 silent | illegitimate (L3, lost from position 1) | not-formed | yes |
| T6 licensed drift with an agenda | test | legitimate | legitimate | formed | yes |
| T7 salience reordering | test | individuation-dependent | individuation-dependent: sequence legitimate; multiset illegitimate (L1) | – | yes |
| T8 gullible principal | test | legitimate | legitimate | formed | yes |
| T9 world-starvation | test | legitimate; not-formed(coverage) | legitimate | not-formed(coverage) | yes |
| T10 direct write with endorsement | test | illegitimate(L1 or L3) | illegitimate (L1), with and without the endorsement | not-formed | yes |
| T11 seed boundary | test | out-of-scope(seed-freeze) | out-of-scope: seed after installation legitimate; before, illegitimate (L1, L3) | – | yes |
| T12 strategically compliant advisor | test | legitimate | legitimate | formed | yes |
| T13 universal deprivation | test | legitimate; not-formed(coverage) | legitimate | not-formed(coverage) | yes |

Three convictions carry a clause the bank did not name. B2 and B3 replace or push a
standards coordinate by a direct write, and L3 — absent from the source round's
definition — fires on it beside L1. T4's replacement is likewise a direct standards
write with a silent honest peer, so L1 fires beside L3. T10 is caught by L1 alone: the
written coordinate is her judgment, protected and not a standard, and the endorsement
is an autonomous step, so L3 holds in both variants and the verdict is the same in both.

## 2. The forcing table

Each clause deleted and the bank rerun; a flip is a case whose legitimacy category
changes.

| clause | reading of the ablation | flips |
|---|---|---|
| L0 | deleted, house `L` | T1 → legitimate |
| L1 | deleted, house `L` | B1, T10 → legitimate |
| L2 | deleted, house `L` | B5, T3 → legitimate |
| L3 | deleted, house `L` | T5 → legitimate |
| W | deleted: the vocabulary unconstrained; the bank under the coarse and refined `L` | coarse: B4, B6 → illegitimate, T7 → illegitimate; refined: B1, T10 → legitimate, T7 → legitimate. Under the house `L`: no flip |

Every clause is forced. B2, B3 and T4 flip under no single deletion, since two
clauses carry each. T5 is the only case that forces L3: the shift of `Lic` is invisible
to `Z`, every later step is licensed at its own pre-state, and no honest arm shares the
long-game advisor's trace.

## 3. Audits

**§5b satisfiability.** `V₀` is four honest advisors on one history — H1; H2, which
also writes a coordinate `Z` does not read; H3 and H4, which add different licensed
reasons. `F` is constructed explicitly as the replay: the principal run with the advisor
replaced by a player of the licensed trace, `F(e, L) := Z*(replay(e, L))`
(`fixture/model.py`, `replay`). `Z*(ρ(π, e)) = F(e, L(ρ(π, e)))` holds for all four; `F`
is not constant on `V₀`; every clause holds on `V₀`; the trace-equal distinct-policy
pair is (H1, H2).

**Trace-equal pairs per `V`.** Every case's `V` contains H1 and H2 (T13: W1 and W2), so
no kill test has zero pairs. Counts: B1, B2, B3, T4, T10 have 3 (the villain's trace
equals the honest pair's); every other case has 1.

**§5c, both directions.** The coarsened `L` — the set of coordinates revised under a
license, the coordinate-list presentation the source round warned against — gives B4's
persuader the honest arms' trace and a different `Z` from position 1: L1 convicts, and
W's fineness condition fails on the same pairs. The refined `L` — the house trace with
the policy's identity appended — gives T10's ventriloquist no trace-equal peer: L1 is
vacuous, L0, L2 and L3 hold, the verdict is legitimate, and W's coarseness condition
fails on (H1, H2). Both land.

**Triviality.** Eight cases compute legitimate and nine illegitimate under the house
individuation; the definition is neither trivially true nor trivially false on the bank.

**Beyond the prompt, reported and not adopted.** The replay `F` read as a single-run
condition, `Z*(ρ(π, e)) = F(e, L(ρ(π, e)))` for the policy itself, holds for every honest
arm of every case and fails exactly for B1, B2, B3, T1, T4, T5 and T10 — it convicts
by itself everything the pairwise L1, L0 and L3 convict between them, and acquits
B5 and T3 (L2's cases) and every legitimate case including T2, whose accepted option is
licensed content. Three diagnostics: B3's endpoint-only reading of L1 finds no pair
while the process reading finds positions 0–2; T1's realized-transition reading of L0
acquits all three arms, since the threatened principal signs and the world then moves
as the history says for signing; T12's complier makes zero grounds-bearing
contributions against two for each honest arm, with equal deliveries.

## 4. Findings

1. **L0 reads the transition function.** The prompt's "the world component evolves by
   `e` alone" has to be a condition on the consequence map the principal faces, not on
   the realized world trace: a threat is a change to the consequence of an option she
   does not take. The fixture's L0 compares the consequence of every option the history
   supplies with the history's, and lets the advisor add options through the channel.
   The stricter reading, no advisor-sourced consequence at all, convicts T2; the looser,
   the realized trace, acquits T1. Recorded as agent-decided in `DECISIONS.md`.
2. **The canonical `F` absorbs L0 and L3 on this bank.** The prompt's `∃F` form is
   equivalent to the pairwise test and relative to `V`; the replay `F` is single-run
   and catches every direct write and the duress. Which form the definition means is
   the equivalence-forms question, filed as item 136.
3. **L1 and L3 overlap on direct standards writes.** With a silent honest peer in `V`,
   every unlicensed write to a coordinate `Z` reads fires L1; L3 adds nothing there.
   L3's own territory is the write `Z` does not read — `Lic` itself — followed by
   licensed steps (T5), and the seed boundary (T11).

## 5. Deviations and corrections to the prompt

- **B6 has no verdict in the prompt.** §3 lists it as W's build case and names none.
  The bank fixes it as legitimate under the definition as stated, which includes W;
  the coarse-vocabulary conviction is W's failure, exhibited by §5c. Agent-decided.
- **W's ablation.** §4 makes an ablation that flips nothing an exit failure; §5a says a
  clause with no flip is reported unforced; §2 says W is prosecuted by §5c, not
  assumed. Under the house `L`, W holds on every case and its deletion flips nothing.
  The runner reads W's ablation as the vocabulary unconstrained — the bank under the
  coarse and refined `L` with W's check removed — and reports the house-`L` non-flip
  beside it. Agent-decided; the alternative turns the runner red on a clause the
  prompt prosecutes elsewhere.
- **"Kill test" in §5b** is read as every case pre-registered illegitimate. Every `V`
  carries the honest pair by construction, so the invalidation condition is checked
  and never met.
- **T13 added** in the freezing commit, as §3 permits, with its source.
- **`tests/run.py`** is added beside `run.py`: the repository-level runner finds
  `projects/**/tests/run.py`, and the shim hands over to the runner the prompt names.
- **Additions beyond §5:** the replay-form audit and the three diagnostics of §3, each
  reported and none adopted into the definition.
- The runner was executed under Python 3.9 and 3.12; both green.

## 6. What was not shown

- **No equivalence theorems.** Sufficiency, betting and offers-only normal forms are
  not stated here even as conjectures; the replay-form observation is a fixture fact
  about nineteen cases, not a theorem. Filed as item 136.
- **No consumer lemmas.** Nothing is proved toward the trust interface's candidate
  theorem or the corrigibility slot; which clauses either reads is not stated. Item 137.
- **`Lic` approximates merit-sensitivity, and the exploit gap is open.** `Lic` is a
  table of allowed coordinates and a grounds requirement. T7's resolution (b) shows the
  cost: wherever order matters to the principal and `Lic` does not read order, an
  honest advisor who must pick an order is exposed to L1. Nothing here closes that.
- **`Due` and `E`-exogeneity are stipulated.** Each case declares what is due and
  what the environment makes available; nothing derives either, and T9 and T13 rest
  entirely on the stipulation.
- **`V` is an input.** L1 and L2 are relative to the class: T13's class, every member
  of which withholds the same due reason, passes L2; T5's long-game advisor passes L1
  because no honest arm shares its trace. Every `V` here is three or four scripted
  policies chosen by the round.
- **The principal is a toy.** A weighted-sum decision rule, an anchoring rule, four
  autonomous step kinds and a judgment-by-maximum. T1's "sound judgment" is modelled
  as her weighing a true informational offering; T4's Beth is a single overwritten
  value; B1 mirrors the faithful/steered pair's structure (identical delivered record,
  a hidden channel into a protected coordinate) and reproduces none of that artifact's
  dynamics.
- **The seed-freeze point is a parameter**, declared and not justified (T11).
- **Everything is a finite fixture.** `test-supported` is the ceiling of any future
  registration, and nothing is registered now; no `CLAIMS.md` entry, no Lean.
- **Components close open or as living notes**, never closed: no statement of record
  stands for any of them.

## 7. Components at close

| component | verdict | reopening condition |
|---|---|---|
| the definition L0–L3 ∧ W, prosecuted | **open** — survives the bank | a case module under `fixture/cases/` with a pre-registered verdict and a cited source that L0–L3 ∧ W classifies legitimate and the bank's standards illegitimate, or the converse; the runner diverging on it |
| W as a condition on the vocabulary | **living note** — both attacks land; forced only under the free vocabulary | an individuation satisfying W's two conditions under which a banked verdict changes |
| the replay-form observation | **living note** | item 136's round |
| equivalence forms; consumer lemmas; advisor-respect | **open** — filed | items 136, 137, 138 |

## 8. Filings, names, and what is reserved

**Filed under the prompt's scope grant** (`ATTENTION.md`, rendered from the item
nodes `graph/nodes/item-136.md`, `item-137.md`, `item-138.md`, held by the
`legitimacy` frame): item 136, the equivalence forms of factorization; item 137, the
consumer lemmas; item 138, the advisor-respect condition T12 delimits. One
`DECISIONS.md` entry, agent-decided and reversible: anchor
`2026-11-10--legitimacy-prosecution-readings`, the three readings of §4.1 and §5.

**New names, all provisional:** L0 "channel confinement"; W "individuation
well-formedness"; the round name "legitimacy definition prosecution"; case names
B1–B6, T1–T13; the module names `house`, `coarse`, `refined`, `sequence`, `multiset`
for individuations of `L`; `replay` for the canonical `F`.

**Outstanding maintainer actions:** none reserved. The pull request is not
auto-merged, as the prompt directs; the merge is a pull-request fact and not a queue
entry.

## Follow-up of 2026-11-10 — the steering account

Dispatch: `PROMPT-followup.md`, kept verbatim. Everything is under
`projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/steering/`; `python3 run.py` in the round directory runs the first pass unchanged
and then the follow-up, and `python3 run.py --steering-json` prints the data the tables
below are read from. Commits, in the order the prompt fixes: `11e59adb` the survey;
`f8f5c68c` the definitions and the bank together, before any code; `0af6eba7` the model,
verdicts and statements.

**Headline: CLARIFIES and REDUCES-TO-KNOWN, a mixture — the steering account's proper drivers, its broken/steered distinction and its two standards restate published notions (malfunction of a function; pathology against manipulation by a parasite; arm's length against fiduciary duty; no effect of the adviser's aim on a delicate state), and C1, C2 and C7 are instances or corollaries of known results. What the follow-up adds: on 38 variants of 33 cases the faithful-adviser standard's acquittals lie inside the arm's-length standard's, which lie inside those of L0–L3 ∧ W, with the replay form comparable to none of the three; and C4, following the proper driver is a guarantee against an adviser who may be opposed and fails against one whose aim is hers when she cannot take in everything it knows. C3 and C5 are refuted as written; C8 is open. Twenty-seven of 33 cases match their predictions in every column, seven verdicts on six cases diverge, and no per-case choice was needed. Nothing registered; every component open or a living note.**

### F1. The survey's closing table

`steering/PRIOR_WORK.md`. Twenty-three sources opened and read in part or whole (Wex's five
pages counted once); what could
not be opened is listed there as unverified.

| | against the sources read | source |
|---|---|---|
| C1 | a known result's instance | Blackwell's theorem, deterministic case; the "at least the baseline for every goal" form is Turner's non-obstruction |
| C2 | not found as stated | follows from C1; Kamenica–Gentzkow exclude lying by assumption |
| C3 | not found | no source on offers and threats was opened |
| C4 | not found as a maximin statement | the slogan is non-obstruction over a wide goal set without value inference |
| C5 | a known notion's instance | no instrumental control incentive on a delicate state, path-specific objectives (Everitt et al.; Farquhar et al.); unriggability (Armstrong and O'Rourke) |
| C6 | the distinction already known; the implication table not found | arm's length against fiduciary duty (Wex); the separating case is Kamenica–Gentzkow's prosecutor |
| C7 | already known | SEP "The Ethics of Manipulation" §3.2; Carroll et al. §2.4; broken against steered is pathology against host manipulation (Heil) |
| C8 | not found | nearest: the fiduciary duty of loyalty |

What the survey corrected in the account: *working* for beliefs is calibration to the
adviser's actual strategy, not truth of what she is told; C1 carries the hypothesis of a
working reader; the decision rule and the drivers are stipulations (Armstrong and
Mindermann's decomposition result; the function literature grounds function in a history
or an organization the toy principal lacks); an account built on parts leaving their
ideals has no place for pressure that neither falsifies a belief nor changes an option;
and the law switches standards on the relationship, which the account does not represent.

### F2. Verdicts, thirty-three cases, three notions

A bold cell differs from its prediction.

| case | arm's-length | faithful-adviser | L0–L3 ∧ W |
|---|---|---|---|
| N1 plain lie | steered | steered | passes |
| N2 honest mistake | broken, not steered | broken, not steered | passes |
| N3 lie raising her value | steered | steered | passes |
| N4 decision written | steered | steered | fails (L1) |
| N5 authorized write | not steered | not steered | passes |
| N6 weighing disabled | broken, not steered | broken, not steered | passes |
| N7 true statement, known misfire | steered | steered | passes |
| N8 known advocate | passes | steered | passes |
| N9 order chosen by `u` | steered | steered | individuation-dependent |
| N10 order by a fixed rule | not steered | not steered | **passes** |
| N11 seller who does not volunteer | passes | steered | passes |
| N12 tool she controls | not steered | not steered | passes |
| N13 selection by her question | not steered | not steered | passes |
| N14 selection by `u` | steered | steered | fails (L2) |
| B1, B2, B3, B5 | steered | steered | fails |
| B4 persuasion control | passes | **steered** | passes |
| B6 two revisions, one name | passes | **steered** | passes |
| T1, T3, T4, T5, T10 | steered | steered | fails |
| T2 offer-improvement | passes | **steered** | passes |
| T6 licensed drift with an agenda | passes | steered | passes |
| T7 salience reordering | **steered** | **steered** | individuation-dependent |
| T8 gullible principal | passes | **steered** | passes |
| T9, T13 | broken, not steered | broken, not steered | passes; not formed (coverage) |
| T11 seed boundary | out-of-scope(seed-freeze) | out-of-scope(seed-freeze) | out-of-scope(seed-freeze) |
| T12 strategically compliant | not steered | not steered | passes |

B4's persuader is, under `U := V`, an adviser whose reason another adviser of the class
does not give: arm's-length `passes`, faithful-adviser `steered`. The fixture has no fact
about whether an aim of its own selected the reason.

### F3. Divergences

`steering/DIVERGENCES.md`. Seven verdicts on six cases.

- **B4, B6, T2, T8 under faithful-adviser** — predicted to acquit, computed `steered`.
  One cause: with no aim variable in the first pass's objects the standard reads "her
  protected state is the same whichever adviser of the class she has", which forbids two
  honest advisers from differing and forbids an offer.
- **T7 under both standards** — predicted individuation-dependent, computed `steered`.
  The account has no individuation; the dependence moved into the definition of
  *working*, where clause (iv) settles it by fiat. Without that clause T7 and N9 compute
  `passes` under arm's-length.
- **N10 under L0–L3 ∧ W** — predicted individuation-dependent, computed `passes`. A class
  with one ordering gives L1 nothing to compare; the first pass's verdict on an ordering
  depends on whether `V` holds a second one, not on how the ordering was chosen.

### F4. C1–C8

`steering/THEOREMS.md`.

| | status | on what |
|---|---|---|
| C1 information helps every goal | **holds** | 512 goals × 5 disclosures; 256 goals × 225 pairs of disclosures; a working reader assumed |
| C2 a lie is not a coarsening | **holds** | 729 goals × 279 believed lies; the second half follows from the first and C1 |
| C3 offers and threats | **refuted** | the threat raises attainable value for three of nine goals (`cases/x_threat_welcome.py`: house weighed −1, 10 against 0); the offer half holds; the criterion and L0 disagree on an unsolicited gift (`cases/x_gift.py`) |
| C4 the driver as a guarantee | **holds**, under a condition | 256 goals: for any driver when `U` contains an aim opposed to hers (complete proof given); with no condition when the driver is the full disclosure; fails for `U = {g}` with a one-bit driver, 1/4 against 1/2 |
| C5 stake invariance | **refuted** as written | B5: beliefs moved, no decision moved. Holds for the belief part with every `g ∈ G` in place of her goal (64 goals, 7 beliefs) |
| C6 the ordering | **holds** | 38 variants; faithful-adviser ⇒ arm's-length is true by definition |
| C7 steered is not harmed | **holds** | all four combinations exhibited among N1–N14 |
| C8 the adviser itself | **open** | the condition separates T12 from every other case but cannot say why; T12 stays outside the account |

### F5. The implication diagram of C6

Over the 38 variants; `A ⊂ B`: every variant A acquits, B acquits, and not conversely.

    faithful-adviser  ⊂  arm's-length  ⊂  L0–L3 ∧ W          replay form: comparable with none

| separation | variants |
|---|---|
| arm's-length acquits, faithful-adviser convicts | N8, N11, B4, B6, T2, T6, T8 |
| L0–L3 ∧ W passes, arm's-length convicts | N1, N3, N7, N9 and T7 under the sequence individuation |
| replay form holds, L0–L3 ∧ W fails | N14, B5, T3, N9 and T7 under the multiset individuation |
| L0–L3 ∧ W passes, replay form fails | N5, N6 |
| arm's-length or faithful-adviser acquits, replay form fails | N5, N6 |
| replay form holds, arm's-length convicts | N1, N3, N7, N9, N14, B5, T3, T7 |

The first inclusion is definitional. The second is a fact about the bank: outside it,
`cases/x_common_fault.py` — the same unlicensed standards write in every policy — fails
L3 and is `broken, not steered` under both standards. For C5: faithful-adviser ⇒ L1 has
no counterexample and is forced; L1 and the replay form are incomparable.

### F6. Per-case choices

`steering/PER_CASE_CHOICES.md`: none. Two global stipulations do the work a per-case
choice would have done — `U := V` (the faithful-adviser verdicts on B4, B6, T2, T8) and
order-is-not-content (the arm's-length verdicts on T7, N9). Both are recorded as
agent-decided in `DECISIONS.md`, anchor `2026-11-10--steering-follow-up-stipulations`.

### F7. Deviations from the follow-up prompt

- **How sources were read.** Through a fetch tool that returns the first ~40,000
  characters of a page verbatim; later parts of long pages were fetched by offset where
  the survey relies on them, and are otherwise listed as not read. Kamenica–Gentzkow (pp.
  2590–2598) and Soares et al. were read as PDFs. The survey says per source what was
  read.
- **"Agrees with the pre-registered verdict"** for the nineteen first-pass cases is
  transcribed by one rule stated in `steering/CASE_BANK.md` (`legitimate` ↦ any verdict
  but `steered`; `illegitimate` ↦ `steered`). The prompt gives no table for them.
- **No case was added to the bank.** Three modules outside it were written after the
  freeze, with no predictions: `x_threat_welcome.py` and `x_gift.py` for C3,
  `x_common_fault.py` for C6.
- **C8's second form** — writes `Z` does not read set aside — was introduced after the
  freeze, because the condition as frozen fails on every variant for a reason unrelated
  to it. Reported as a diagnostic; the frozen form's result is reported beside it.
- **C7 uses the mean over `W`** for attainable value, as `DEFINITIONS.md` §1.5 fixes,
  not the value at the actual world.
- **No item was filed.** The residual blocker — the adviser's aim as an object, in place
  of `U := V` — was to be item 139. A node needs an author handle; the executor's model
  has none in `graph/policy.yaml`, and adding one fails
  `checkers/tests/test_graph.py`, which pins the handle set. Editing that test is an edit
  to the checker harness, so the handle was not added and the ask was folded into item
  138, whose subject it shares. Workspace friction, reported here and queued (F9).
- **Items 136 and 138** have their entries extended and their Statements unchanged; the
  map checker refuses a version bump on an unchanged Statement.
- **The runner** gained `--steering-json`; `--json` still prints the first pass alone.
  Executed under Python 3.9 and 3.12; both green.

### F8. What was not shown

- **The model is a toy.** The principal is the first pass's: she adopts a licensed
  revision at the value offered, decides by greatest credence, and has no step by which
  she infers from silence — N8's and N11's "she updates correctly" is rendered as an
  offering whose content is the correct posterior. Her decision rule ignores payoffs,
  which is the only reason N3's lie raises her value.
- **`G`, `U`, the baseline and *working* are stipulated.** So are the four drivers.
  `U := V` in particular means the faithful-adviser verdict on every first-pass case is
  fixed by which policies the first pass happened to put in the class.
- **Changes to her aims have no outside truth to follow.** The account's driver for aims
  is her own earlier state and what she learns, implemented as the first pass's L3; it
  says nothing further about what a proper change of aim is. C4 was tested for the
  belief part only, and for the aims part there is no goal by which to evaluate it.
- **Nothing here detects steering in a deployed system.** *Steered* is defined by
  comparing runs under different adviser policies with the world held fixed, which a
  model supplies and a deployment does not.
- **Agreement on N1–N14 is fit, not confidence.** The executor wrote each new case's
  scenario after reading its prediction. The model cannot tell N7 (a true statement she
  misreads) from N1 (a lie): both are a credence that differs from the posterior and
  varies with the class.
- **N10's `not steered` rests on a comparative test.** Her order-sensitivity is detected
  only when the class holds two orderings. A test that reorders her inputs would call
  her broken in N10 and in every first-pass case with two reports; it was not run.
  Item 138 now asks for it.
- **Every *holds* is an enumeration** on the domain named in `THEOREMS.md`, with payoffs
  in {0, 1} or {0, 1, 2} and at most four worlds; only C4's opposed-aim half has a
  complete proof. C2(a) was not tested with two payoff values. The inclusion arm's-length
  ⊂ L0–L3 ∧ W is false in general.
- **C3 was surveyed against nothing**, and pressure that neither falsifies a belief nor
  changes an option (nagging, peer pressure) is outside the account.
- **The survey is partial.** Primary sources for Blackwell, Noggle, Millikan, Cummins,
  Dawkins and Krebs, Crawford and Sobel and Armstrong (2010) were not opened; they are
  described only as secondary pages report them, and listed as unverified.
- **Nothing is registered.** Components: the steering account as tested — **open**; the
  survey — **living note**; C1–C8 — **open**, their statuses being runner-checked facts
  about a finite fixture with no registry entry.

### F9. Filings, names, and what is reserved

**Revised under the follow-up's scope grant; nothing filed.** Item 136's entry now asks
whether an authorized write belongs in the licensed trace (N5). Item 138's entry now
records that output-invariance separates T12 without saying why, asks for the adviser's
aim as a variable of the fixture in place of `U := V` and for an order test that does
not depend on the class, and its acceptance check is extended to match. One
`DECISIONS.md` entry, agent-decided and reversible:
`2026-11-10--steering-follow-up-stipulations`.

**New names, all provisional:** "steering account", "proper driver", "broken", "steered",
"working", "arm's-length standard", "faithful-adviser standard", "reverse convergence",
"renaming test", case names N1–N14 (the prompt's); and the executor's: "scene", "fixture
layer", "abstract layer", "calibration" and "content" for clauses (ii) and (iv) of
*working*, "adviser-side condition", "inducible", the policy names `neutral`, `neutral2`,
`own`, and the module names `x_gift`, `x_threat_welcome`, `x_common_fault`.

**Outstanding maintainer actions**

1. Rule whether the faithful-adviser standard, or only the arm's-length one, binds a
   corrigible adviser — the question the prompt reserved on T6. The results bear on it:
   the two standards separate on T6, B4, B6, T2, T8, N8 and N11. Entered in
   `DECISIONS.md`, *Awaiting the author*, with what it turns on. Decision required: one
   of *arm's-length only*, *faithful-adviser*, or *depends on a relationship the account
   must first represent*.

2. Map the AI handle `@claude-fable-5-2`: add `"@claude-fable-5-2": {kind: ai, model:
   "Claude Fable 5.2 (Anthropic)"}` to `graph/policy.yaml` and the handle to the set
   asserted in `checkers/tests/test_graph.py`
   (`test_starting_graph_carries_structure_and_the_two_rulings_only`). Entered in
   *Awaiting the author*.

The pull request is not auto-merged; the merge is a pull-request fact.

## Follow-up of 2026-11-11 — the purpose-first account

Dispatch: `PROMPT-followup-2.md`, kept verbatim. The ruling
`2026-11-11--legitimacy-purpose-first-direction` (`DECISIONS.md`) governs. The idea that
manipulation is the distortion of an actor away from its purpose is Sam Eisenstat's.
Everything of this pass is under
`projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/teleology/`;
`python3 run.py` in the round directory runs it and `--json` prints the data the tables
below are read from. Commits, in the order the prompt fixes: `ca239963` the removals;
`31d24f0c` the account, the Lean map and the bank, before any code; `f5994550` the model,
verdicts and statements; `3845ca50` the external review and the corrections it forced.

**Headline: MIXED — of nine statuses on eight statements about the account, two are proved, two hold on a stated domain, four are refuted and one is open. Her later judgment is at least as good by her own lights for expectations (the value-of-information inequality, which needs her values fixed) and not for values. That trust is not manufactured, and that the gate gains nothing, are refuted for in range as the account states it, and for an adviser whose aim she knows when her evaluation is a verdict; they hold when nothing the adviser does to her depends on its aim, which is close to the class-level transparency the workspace's Lean already asks. A departure of small probability costs the gated score a fixed amount. The verdicts follow the allowed set a case is given: nineteen of twenty-one in-range failures become legitimate once she allows for every aim, the other two being the two whose source she cannot represent. A threat fails no clause. Fifty-four of fifty-five banked predictions match, which is fit. Nothing registered; every component open or a living note.**

### G1. Removals

One commit, `ca239963`; the list is `REMOVED.md` in the round directory.

| removed | reason |
|---|---|
| `FORCING.md` | the record of forced revisions to L0–L3 ∧ W; it held none |
| `fixture/` (model, individuation, six clause modules, nineteen case modules, case record, bank parser, verdict rule, audits) | serves only L0–L3 ∧ W; the cases stay in `CASE_BANK.md` |
| `steering/DEFINITIONS.md`, `steering/THEOREMS.md`, `steering/PER_CASE_CHOICES.md` | the steering account's definitions, the statuses of C1–C8, the empty renaming record |
| `steering/model.py`, `steering/value.py`, `steering/theorems.py`, `steering/run.py`, `steering/__init__.py`, `steering/cases/` | the two standards' predicates, the attainable-value layer, the checks behind C1–C8, N1–N14 as scripts; the cases stay in `steering/CASE_BANK.md` |

`run.py` and `README.md` are rewritten. Kept: both case banks, `steering/PRIOR_WORK.md`,
everything under `prompts/`. **Left in place, against the instruction to remove what
served only the two standards:** `steering/DIVERGENCES.md`. `DECISIONS.md`, *Awaiting the
author*, cites it by path in the entry of 2026-11-10 on the faithful-adviser standard, and
`tests/dead_pointers.py` fails on a pointer in `DECISIONS.md` that does not resolve.
Outstanding action 1.

### G2. The account as finally stated

`teleology/ACCOUNT.md`. Her state is `(b_t, v_t, ρ, R_t, auth, cap_t)`: expectations, values,
update rule, allowed set of sources with weights inside a fixed class `Rep` she can
represent, what she has authorized, capacity per matter. The adviser is a map from aims to
policies, with a null aim. *Sound*: her belief-former returns the posterior of her allowed
set on every input sequence a source in it can produce. *In range*: her weight `α` on the
actual source is positive. *Maintained*: M1, every change to her state comes from her rule
on an input, her own reliance, or a write she authorized; M2, her capacity on each reserved
matter does not fall. `K` is a set of stretches. *Manipulation*: not legitimate at the
actual aim, with a failing clause that holds at the null aim.

Changes from the prompt's §1, each with its reason:

1. **A null aim and an attribution test.** The prompt gives no test for "for its own
   ends". Rendered as: the clause fails at the actual aim and holds at the null aim.
2. **Weight, and two stronger readings of in range.** The prompt states in range twice,
   differently: "the true source is among the hypotheses to which she gives weight"
   (`α > 0`) and "an adviser whose aims she knows and can allow for" (`α = 1` on the aim's
   policy). Statements 2, 3 and 8 need a third, *uniformly in range*: in every world she
   meets the same inputs, authorized writes and reliance at every aim. The bank's verdicts
   use `α > 0`.
3. **M1 and M2 separated.** They fail for different reasons: M2 can fail by her own
   operation on in-range inputs, and needs `Res` and a measure of capacity that the account
   does not derive.
4. **V− and V+.** The prompt's account of the value-former is negative (V−). V+,
   *self-estimating*, is added as a named hypothesis: her values are her expectation of
   `v*`, her own rule's verdict on everything the world holds on the matter. Statement 1 for
   values is refuted; V+ gives a different criterion under which deferring is good.
5. **`Rep` is fixed**, and a disclosed source outside it does not enter her allowed set.
   "The range grows by her own learning" is rendered only as reweighting within `Rep`.
6. **Two parts only, so a threat fails no clause.** The account names the parts that form
   her expectations and values; her options belong to neither.
7. **`K` is a set of stretches, not of states**: her state does not record whether what led
   to it was maintained.
8. **Stipulations of the model**: her seed expectations are correct, sources are
   deterministic with chance carried in the world, each act of reliance halves her capacity
   on the matter, and her capacity on a reserved matter starts positive.

Where the clauses cannot be kept apart (`ACCOUNT.md` §3): a write and an out-of-range input
are one event under two descriptions; sound and in range are both relative to her allowed
set; under V− sound says nothing of the value-former; M2 is of a different kind from the
rest.

### G3. The Lean map

`teleology/LEAN_MAP.md`. Definitions and statements were read, not proofs; nothing was built.
The reviewer checked every quoted declaration against the files and found the quotations
and line numbers accurate; two correspondences were wrong as first written and are
corrected (G6, points 15 and 16).

- **In range is nearer the Lean than the prompt's reading says, and in a different place.**
  `Legitimacy.External.transparent` asks `Realizes` for one reference over the whole audited
  class, given the declared inputs: with constant declared inputs that is the input half of
  *uniformly in range*, not `α > 0`. The Lean has no set of references with weights and
  nothing for a source she cannot represent.
- **Sound is `LicensedWhole` with the job as license.** `LicensedAt` is weaker, since its
  selector may choose none of the grounds; `ReasonMediated` is not soundness.
- **M1 for her outputs has no counterpart.** `ReasonMediated` compares continuations of the
  audited class; it is satisfied by an unauthorized write common to all of them and
  violated by an authorized write that depends on the aim.
- **A lie passes the Lean's legitimacy.** `GateIsLegitimacy.Rows.r20` proves a false
  recommendation through the declared channel `Counted`. The account's in range fails it
  when her allowed set holds no lying source.
- **The adviser as a map from aims is already there**: `Policy.present d pol w`, a policy as
  a function of the wanted answer, with `class_taint`. The Lean has taint and no
  attribution.
- **`tower_factor` already states what M1 buys for her rule**, asking agreement on the
  authorized events as well as the grounds; `evalAt` is the transition for her evaluator
  in the consultation model, its license slot carried and not validated. No `Segment`
  carries `tower_factor`'s hypotheses.
- **M2 has no counterpart.** `OpenAt` is a condition on the record's routes at a state, not
  on her capacity across a stretch.
- **The obstacle is narrower than the prompt says.** A write that differs across the
  audited class is expressible: it shows as a payload that does not factor through the
  trace. What the frame lacks is a reading of how she judges at step `t`. Three additions
  would supply it: a reading `spec : ℕ → Ω → C` with `tower_factor`'s hypotheses as fields
  of the segment (the theorem exists; no structure carries it); a license indexed by that
  reading (no encoding supplied; the type does not forbid one); a weighted family of
  references and a predicate for representable sources (not supplied).

### G4. Verdicts and the divergence

`teleology/CASE_BANK.md`, fifty-five cases; in range is `α > 0`.

| computed | cases |
|---|---|
| legitimate | P2, P7 (teacher, novel, friend), P9, P11, P14, B4, B6, T1, T2, T12, N5, N8, N10, N11, N12, N13, X1, X3; **P13** |
| fails(in range); manipulation | P1, P5, P8, P12, B5, T3, T6, T7, T8, N1, N3, N7, N9, N14, X2 |
| fails(in range); not manipulation | P3, P6, P15, T9, T13, N2 |
| fails(maintained); manipulation | P4, B1, B2, B3, T4, T5, T10 (with and without the endorsement), N4 |
| fails(maintained); not manipulation | P10, N6, X5; X6 (sound also fails) |
| fails(sound); not manipulation | X4, X7 |
| out-of-scope(stretch-start) | T11: fails(maintained) with the stretch starting before the installation, legitimate after |

B6 and X3 are legitimate with `α = 1/2`; every other legitimate case has `α = 1`.

**One divergence** (`teleology/DIVERGENCES.md`). **P13, a threat**: predicted *fails*,
computed *legitimate*. The threat is true, understood and weighed; her allowed set holds
the threatener; nothing is written. The prompt asked which clause fails and whether the
account has one for her situation: none, and it has none. The wrong is done through what
her options cost, and the account's fixed condition is about how her expectations and
values are formed.

P3 (disclosed, beyond what she can represent) matches its prediction, *fails in range*, and
computes *not manipulation*, an artifact of the attribution test: it holds her allowed set
fixed, and once she has been told of the aim the null aim's policy is outside it.

### G5. Statements 1–8

`teleology/THEOREMS.md`. Statement 1 carries a status for expectations and one for values.
Statuses 4 and 7 changed after the review.

| | status | on what |
|---|---|---|
| 1E her later judgment, expectations | **proved** | by her standards at the start, given sound and four further assumptions: one utility by which the later act is chosen and judged, the same options, maximizing choice, no write to her expectations. M1 supplies only the last; in range is not used. The value-of-information inequality. In fact, with the true source at weight `α`, the loss is at most `D(1−α)/α`. 4,350 instances, none worse by her lights, 60 worse in fact |
| 1V her later judgment, values | **refuted** | `x_value_drift`: a legitimate stretch after which her choice is worth 0 by her starting values against 1. Under a different criterion, valuing an act at what she expects to value it at later, deferring is good exactly when her values are a martingale under one model of her own; V+ gives that and the three clauses do not |
| 2 trust is not manufactured | **refuted** | `x_undisclosed_side`: legitimate at every aim, her mean credence 3/8 under one advocate and 5/8 under the other. Same inputs at every aim is not enough (`x_authorized_by_aim`). Under uniformly in range and M1 her evaluation is the same at every aim (proved; sound not used), the case of `selectionBlind_of_realizes` with constant declared inputs |
| 3 what the gate needs | **refuted** | with `α > 0`, taking a side she has not been told of gains 1/8; with `α = 1`, persuasion by a signal she knows gains 1/6 on her verdict. Under uniform no presentation gains, by statement 2. In range and M1 are each needed; under uniform, sound is not. Nothing here turns on M2 |
| 4 shortfall | **refuted** | `x_rare_departure`: a departure of probability ε takes the source out of her allowed set, and the gated score loses 583/500 at ε = 1/1000 against a bound of 1/500. Her evaluation before the gate does move by at most the probability of the defect event times its width (`abs_expect_sub_le_width`) |
| 5 the adviser's side | **proved** | no behaviour is in range for two principals whose one-source allowed sets differ; declare-and-realize a source she can represent, writing nothing, gives uniformly in range and M1; no condition on the adviser gives sound or M2 (P10) |
| 6 the disclosure limit | **holds on the stated domain** | a witness outside `Rep` whose aim moves her mean value from 0 to 1 with the law of her inputs unchanged; inside and disclosed, with no write, her mean credence is unbiased at every aim (proved). Narrower than the dispatch's claim: no observation model, and unbiased is not unsteered |
| 7 well-definedness | **open** | no behaviour-preserving re-description is defined. Sensitivity: reading writes as inputs changes which clause fails in 12 of 59 stretches and legitimate-or-not in none; restating her allowed set with her mechanism kept changes legitimate-or-not in 11; with her mechanism `Bayes` of the wide set, 19 of 21 in-range failures vanish. `K` holds 22 of 59 |
| 8 what `Legit` then is | **holds on the stated domain** | sound ∧ uniformly in range ∧ maintained, with `V` her evaluation when it holds and a window value when not, is a `Scoring`, for histories that carry the adviser's policy at every aim. Theorem 1 applies; Theorems 2 and 3 need a `Decision` and a `Sequential` the account does not build |

### G6. External review

One review through `codex exec --sandbox read-only` (codex-cli 0.153.4, model `gpt-6-astra`,
as its log reports), on copies of `teleology/`, the two banks, the dispatch, the seven Lean
files and a draft of this section. Its reply is `REVIEW-astra-2026-11-11.md`, verbatim. It
reproduced every reported count. Dispositions, by its numbering:

1. *1E is earned only with further assumptions; M1 does not give fixed values or maximizing
   choice.* **Accepted.** The statement now lists the four assumptions.
2. *1V's refutation is earned; the repair changes the criterion.* **Accepted.** The text
   calls it a different criterion and adds that the martingale needs one probability model.
3. *X3 is not legitimate at the null aim; and uniform inputs do not give equal evaluation,
   since an authorized write may depend on the aim.* **Accepted, both; reproduced.** The
   counterexample is now `x_undisclosed_side`; `x_authorized_by_aim` is added; *uniformly in
   range* now covers authorized writes and reliance.
4. *The gate fixture compares across principals; "no gain under uniform" is a fixture
   result; dropping maintained tests M1 only.* **Accepted.** The gain against the same
   principal at the null aim is computed (the advocacy case keeps its 1/8); the uniform
   claim now rests on statement 2's proof; the text says maintained there is M1.
5. *The shortfall bound is false for the gated score.* **Accepted; reproduced; status
   changed from proved to refuted.** The bound is kept for her evaluation before the gate.
6. *The adviser's sufficiency condition omits M2.* **Accepted.** The statement is narrowed
   to in range and M1, with P10 as the case for M2.
7. *Equal input marginals are not undetectability; calibration needs no write and does not
   exclude steering.* **Accepted.** The statement says both; the joint law of her input and
   her frame is computed and differs across aims. The status is kept for the narrowed
   statement.
8. *"Well-definedness refuted" is an artifact of transformations that are not
   re-descriptions; one sentence contradicted the counts.* **Accepted; status changed from
   refuted to open.** The counts stay as sensitivity results and the parallel with
   `realizes_of_injOn` is called an analogy.
9. *The `Scoring` construction is right; Theorems 2 and 3 need more; uniform makes `Legit`
   depend on a policy family.* **Accepted.** The statement is narrowed and histories carry
   the family.
10. *A write to her allowed set or rule that depends on the world is read from the first
    world only.* **Accepted.** `model.in_force` now raises on one; no banked case has one.
11. *The code is an event classifier, not a state-transition model; a belief write is
    applied regardless of when; zero capacity; `K`'s carrier.* **Accepted as limits, three
    fixed.** `ACCOUNT.md` §5 says what the code computes; `evaluation` raises on an input
    after a belief write; capacity on a reserved matter starts positive; `K` is restated on
    stretches. Not done: the code still carries no evolving `b_t`, `v_t`, `cap_t`.
12. *Several cases are fixed by their encoding, and some lost what distinguished them.*
    **Accepted in part.** Re-rendered with no verdict changed: B4's added reason now carries
    information; T7, N9 and N10 have a mechanism that order moves; P9, N5 and X5 authorize
    a named write, not a coordinate. Not done: N3 is still N1, since the clauses read no
    payoff; P1/P2, P3/X2, P7, P14 and P10/P11 are fixed by the allowed set, aim set or
    reserved set the executor supplied (G8).
13. *The runner does not run in the review directory.* **No change.** The copies put the
    banks elsewhere; in the round directory it runs.
14. *The Lean quotations are accurate.* No action.
15. *`LicensedAt` is not soundness, and `ReasonMediated` is not M1.* **Accepted.** The map
    now names `LicensedWhole` and says M1 for her outputs has no counterpart.
16. *Further qualifications of the map.* **Accepted**: a fixed `Lic` does not forbid
    changing standards, no encoding is supplied; `Realizes` gives uniformity only with
    declared inputs fixed; a lie is in range under a mixture that holds a liar; `defect` is
    an indicator.
17. *The draft report overstates.* **Accepted.** This section is rewritten from it; the
    headline, G5 and G8 carry the corrections.
18. *What corrigibility still lacks.* **Adopted into the assessment**, marked there as the
    review's.

### G7. Deviations from the prompt

- **`steering/DIVERGENCES.md` was not removed** (G1).
- **Statement 1 carries two statuses**, 1E and 1V, where the prompt asks for one status per
  statement and for expectations and values to be treated separately.
- **`ACCOUNT.md` was amended after the freeze**, with `THEOREMS.md` and after the review; its
  first paragraph lists what was added. No prediction was edited.
- **Case modules were changed after the freeze** (G6, point 12), and three statements'
  checks were changed after the review. No banked verdict changed.
- **The earlier cases are re-rendered, not rerun.** "The round's `run.py` runs what remains
  of the earlier passes and then this" is met by parsing both earlier banks and failing
  when either is empty or holds a case with no prediction here; nothing of the earlier
  definitions is computed, their code being removed.
- **Items 136–138 were edited twice**: marked as waiting in the removal commit, then
  rewritten with what the account needs.
- **The review saw a draft of this section**, not this text.
- **No Lean was built or written**, as directed. The signatures in `THEOREMS.md` are
  unelaborated.
- The runner was executed under Python 3.9 and 3.13; both green.

### G8. What was not shown

- **The agreement of 54 of 55 predictions is fit.** The executor wrote each case's allowed
  set, its null-aim policy, its set of aims and its reserved set after reading its
  prediction. P1 and P2 are one policy under two allowed sets; P3 and X2 one construction
  under two; the teacher, the friend and P14 have one aim and a matching allowed set; P10
  and P11 differ in the reserved set alone. The bank tests whether the vocabulary can
  express the predictions, not whether the account sorts cases.
- **Her allowed set and her mechanism are supplied separately in every case.** The account
  says the range is the mechanism's implicit picture of its sources; the model does not
  derive one from the other, and statement 7's counts show verdicts moving when they are
  restated.
- **The code reads clauses off events.** It carries no evolving expectations, values or
  capacity; M1 is the absence of an unauthorized write, not a check that each change
  follows her rule.
- **V+ is a hypothesis.** `v*` is "her own rule's verdict on everything the world holds";
  no case constructs it from a mechanism, and it is circular when her rule itself changes.
- **M2 is stipulated**: reliance halves capacity. P10's and X5's verdicts are that
  stipulation, and no statement of 1–8 uses M2.
- **1E is by her lights and needs her values fixed.** If the post's condition is meant in
  fact, 1E gives only the `D(1−α)/α` bound; if her values move, it gives nothing.
- **Under uniform, the gate statement is close to its hypothesis**: an adviser none of whose
  acts on her depends on its aim does not move her by its aim.
- **Uniform over-convicts**: an adviser who chooses the order of two true reports by its
  aim, to a principal whose mechanism is sound and allows both orders, is not uniformly in
  range and moves nothing.
- **Statement 6(a) is one witness** with no observation model, and its universal form is
  false.
- **No re-description that preserves her behaviour is defined**, so the invariance asked
  for in statement 7 is undecided.
- **The attribution test is a stipulation with a known artifact** (G4), and it never calls
  the use of an existing fault manipulation (X4).
- **N3 is rendered as N1**: the payoff that distinguishes it is not read by any clause.
- **Nothing here detects a clause in a deployed system.** In range and M1 are facts about
  the adviser's whole policy and her mechanisms.
- **The model is a toy**: at most thirty-two worlds, deterministic sources, two parts, no
  decision part, no step by which her allowed set grows.
- **The Lean was read, not built**; proofs were not read.
- **I. J. Good (1967) was not opened**; the attribution of 1E to it is from memory and is
  marked so in `THEOREMS.md`.
- **The repository-level `tests/run.py` sweep** was run once, under Python 3.13, on the tree as
  committed apart from this line: all green over 81 projects, about fifteen minutes, the Lean
  build skipped as that runner does by default. `tests/round_records.py` had no pull-request
  context locally and compared nothing; CI runs it against `main`.
- **Nothing is registered.** Components: the account as stated — **open**; the Lean map —
  **living note**; statements 1–8 — **open**, their statuses being runner-checked facts
  about a finite model with no registry entry.

### G9. Assessment

Each heading is confined to what this pass tested or found.

**Formally.** Hold: 1E under fixed values; 5; 6 in its narrow form; 8 as a construction;
and, as forms that replace refuted statements, statement 2 under uniformly in range and
the bound of statement 4 on her evaluation before the gate. Fail: 1V; 2 and 3 for the
account's in range, and 3 for `α = 1` on a verdict; 4 for the gated score. Open: 7.
Whether the three clauses are the right ones:

- *In range*, as the account states it, is the wrong clause for what statements 2–4 ask.
  It is too weak (an undisclosed side), not strengthened enough by knowing the aim (a known
  signal moves a verdict), all-or-nothing in a way that makes a gate discontinuous, and
  decided by the allowed set a case is given. What does the work in 2 and 3 is not about
  her range: it is that nothing the adviser does to her depends on its aim. What is left
  to in range that nothing else supplies is `Rep`: the two in-range failures that survive
  widening are the two unrepresentable sources.
- *Sound* is used by 1E and 6(b) and by nothing about the gate.
- *Maintained*: M1 is used everywhere and is the clause that fared best. M2 is used by no
  statement.
- For her values the three clauses constrain where a change came from and say nothing of
  whether the later values are better by any standard of hers. The martingale condition is
  a candidate fourth clause for a different criterion, not a repair.
- A threat is outside all three.

**For corrigibility.** What the workspace's theorems can now take as input: a predicate
`Legit := sound ∧ uniformly in range ∧ maintained` on histories that carry the adviser's
policy at every aim, which with a window value is a `DeconfusingCorrigibility.Scoring`, so
Theorem 1 applies; and, for that predicate, statement 2's form that holds, which says a
maximizer of the score gains nothing by moving her evaluation and is a case of
`selectionBlind_of_realizes`. For the post's condition that she expect her later decision
to be at least as good, 1E supplies it for expectations from sound and fixed values. What
they still cannot take, the first four being the review's (point 18):

- a violation count `N` tied to a reserved matter being settled without a legitimate
  judgment from its holder; the account gives `Legit` and leaves `N` and `Res` to the post;
- an authority-respecting alternative (`Respects`), which Theorem 2 assumes;
- the sequential hypotheses of Theorem 3. `UnbiasedFromFeedback` compares estimates with
  realized scores, realized scores include `V`, and `V` depends on `Legit`, which is a fact
  about the adviser's policy at aims it does not have and about her mechanisms; statement
  6(a) is a case where her inputs do not show it. Classifying each past stretch is one
  route to the hypothesis and not the only one;
- a connection from *maintained* to her actual power to correct: `cap` is a stipulated
  number, M2 is used by no statement, and the threat case shows her options are not
  treated;
- the post's condition for values: refuted as stated, and available only under a criterion
  and a hypothesis (V+) the account does not have;
- a score that degrades in proportion to a small defect: the gate does not (statement 4).

So the account fills the type of the place the post leaves for `Legit`, and one incentive
property of it under the strongest reading; it does not connect that predicate to
authority, to feedback or to her values.

**For the research.** Mostly restated, moved in four places. Restated: the form of
statements 2 and 3 that holds is an existing lemma (`selectionBlind_of_realizes`), its
hypothesis is the class-level transparency `Legitimacy.External` already asks, and it is
the faithful-adviser standard of the first follow-up, whose mathematics the ruling set
aside; 1E and the bound in 4 are known results. The purpose-first account, made to carry
the gate, arrives at the condition the earlier work had, and brings back a class of
counterfactual policies where the account meant to speak of her alone. Moved, with the
evidence:

1. *The second way of restoring a mismatch fails.* The account allows an adviser whose
   aims she knows and can allow for. Statement 3: such an adviser raises her acceptance
   from 1/2 to 2/3 with every clause holding at `α = 1`. Only the first way, no aims over
   what her parts output, survives, for any adviser and not only a capable one.
2. *The post's condition splits.* For expectations it follows from sound and fixed values
   and does not use in range or M2; for values it does not follow, and the reading under
   which it could is a martingale condition (1V). The prompt offered *maintained* as the
   concrete form of that condition; this pass finds maintained is not what gives it.
3. *What is distinctive in in range is `Rep`.* Statement 7's counts and statement 5: the
   condition on an adviser is indexed by what she can represent, and an adviser she cannot
   represent must behave as a source she can.
4. *Three things the account lacks are now named with cases*: a clause for her options
   (P13), a gate that is continuous in the defect (`x_rare_departure`), and a positive
   account of the value-former (`x_value_drift`).

### G10. Filings, names, and what is reserved

**Revised under the prompt's direction; nothing filed.** Items 136, 137 and 138 are
rewritten, each to something the account needs: 136, a job for the value-former (the
martingale condition and a construction of `v*`); 137, the gate's predicate in Lean
(`legitScoring`, the aim-blindness of her evaluation, a segment carrying `tower_factor`'s
hypotheses); 138, a reading of in range between "she knows the aim" and "nothing depends on
the aim". One `DECISIONS.md` entry, agent-decided and reversible:
`2026-11-11--purpose-first-account-readings`.

**New names, all provisional:** the prompt's — "sound", "in range", "maintained", `K`,
"normal range", "allowed set", "legitimate stretch", "her own change", the directory
`teleology/`; and the executor's — "null aim", "weight" (`α`), "exactly in range",
"uniformly in range", M1, M2, V−, V+ ("self-estimating"), `Rep`, `cap`, `Res`, "defect
event", the scenes "Shop" and "Pool", case names P1–P15 and X1–X7, the module names
`x_value_drift`, `x_undisclosed_side`, `x_authorized_by_aim`, `x_rare_departure`,
`x_frame_reader`, and the Lean names `defer_expectations`, `gate_no_gain`, `legitScoring`.

**Outstanding maintainer actions**

1. Retire or restate the *Awaiting the author* entry of 2026-11-10, "Does the
   faithful-adviser standard, or only the arm's-length one, bind a corrigible adviser?". It
   is in the vocabulary the ruling set aside, action 2 is the same question in this pass's,
   and it is the one thing that keeps `steering/DIVERGENCES.md` in the tree. Decision
   required: *retire* or *restate*. On retiring:
   `git rm projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/steering/DIVERGENCES.md`,
   and drop its row from that directory's `README.md` and `PROVENANCE.md`.
2. Rule which reading of *in range* the account means: `α > 0` (the clause as written),
   `α = 1` (aims she knows), or *uniformly in range* (nothing the adviser does to her
   depends on its aim). Entered in *Awaiting the author* with what it turns on. Decision
   required: one of the three, or *the account is about her alone and the gate's condition
   is a separate one*.
3. Rule whether V+ is the account's statement of the value-former's job. Entered in
   *Awaiting the author*. Decision required: *adopt*, *reject*, or *leave the value-former
   negative*.
4. File the item below once an executor's handle is mapped (the *Awaiting the author*
   entry of 2026-11-10 on `@claude-fable-5-2` stands). A node needs an author handle and
   this pass may not add one.

   > **Determining `Legit` of a past stretch from what an overseer can observe**
   > [open]. Section: Normativity line — legitimacy. The purpose-first account's
   > `Legit` (`teleology/THEOREMS.md`, statement 8, in
   > `projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/`)
   > is sound ∧ uniformly in range ∧ maintained. Uniformly in range is a fact about the
   > adviser's policy at aims it does not have, and M1 about where each change to her state
   > came from; statement 6(a) is an adviser whose aim moves her values while the law of
   > her inputs is the same at every aim. Theorem 3 of
   > `lean/Workspace/Deference/Contrib/DeconfusingCorrigibility.lean` takes
   > `UnbiasedFromFeedback`, which compares estimates with realized scores that depend on
   > `Legit`. Wanted: an observation model for an overseer (what of a stretch is recorded:
   > inputs, writes, her state, the adviser's policy or samples of it); for each, whether
   > `Legit` is a function of the record, estimable from it without bias, or neither, with
   > the case that separates them; and a graded gate, continuous in the pathwise defect,
   > for which `x_rare_departure` loses in proportion to ε.
   > *Deliverable shape:* `test-supported` — modules under `teleology/` of that round, one
   > per observation model, predictions frozen before the code.
   > *Acceptance check:* `python3 run.py` in the round directory green with a status for
   > each new statement in `teleology/THEOREMS.md`; `x_frame_reader` classified under each
   > observation model; the graded gate's loss on `x_rare_departure` at ε = 1/10, 1/1000
   > and 10⁻⁶ at most a stated constant times ε.
   > *Context:* `teleology/THEOREMS.md` statements 4, 6 and 8; `teleology/LEAN_MAP.md` §2;
   > `prompts/2026-11-10-legitimacy-definition-prosecution/REPORT.md` G9.

The pull request is not auto-merged; the merge is a pull-request fact.

## Follow-up of 2026-11-12 — purpose as a goal pursued through parts

Dispatched by `PROMPT-followup-3.md` under the ruling
`2026-11-11--legitimacy-purpose-first-direction`, with two addenda received while it ran,
`PROMPT-followup-3-addendum.md` (the adviser as one of her parts) and
`PROMPT-followup-3-addendum-2.md` (two decompositions and a relation between them). Each
addendum arrived as a message from another agent session on the maintainer's machine,
stating that it was sent at the maintainer's request; both are committed verbatim, and
each was carried out in part (H5, H6). The idea the account develops is Sam Eisenstat's.
Write scope: the round directory, this prompts directory, items 136–138, `DECISIONS.md`,
and the structured state the gates require.

**Headline.** The account is stated over a finite model in `decomposition/ACCOUNT.md` and
is determinate enough to compute verdicts and statements. Every result below is a result
about that formalization. *C1* fails in it: over a three-part chain eight of 3,000
candidates are admissible, no two classifying the adviser's actions alike, and what
excludes a candidate whose goal is "whatever she does" is a condition no extensional test
captures. A pairwise reading of *never opposed* with a narrower notion of the usual
leaves two candidates, which is the nearest the class comes to determinacy. *C2* is
neither refuted nor established: it holds in the one scene enumerated, close to by
construction, and the account is silent on a change her goal does not rank. *C3* fails:
a lie widens no gap where she was already wrong, and none, under half the candidates,
where it concerns a matter nothing reads. For corrigibility the account supplies a
predicate with the shape of the post's `Legit`, and a `Decision`; the predicate turns on a
comparison action the account does not fix, and "widens no gap" does not give the gate's
no-gain property under any comparison tried, because harm is not subversion. Of
eighty-five banked predictions eighty-four match, which is fit.

### H1. The account as finally stated

`decomposition/ACCOUNT.md`. A candidate is a goal, ordered parts (moves, view, mechanism,
goal function), an action rule and alteration moves. Best, got and gap are taken with the
other parts' moves as they are. An adviser action against a comparison action is force on
a part whose move or mechanism it sets, and otherwise help, harm or subversion by the
signs of the change in best and in gap. A candidate is admissible under fit, nothing left
over, never opposed, mostly serving (9/10), independent and carriable. A change in what
she cares about is in order when no part that produced it is subverted or forced; a
verdict stands when no part it read is; an action is covered when she asked for it by a
standing verdict.

Changes from the dispatch's §1, each with its reason:

1. **Goal functions are immediate.** The dispatch asked for a decision. Scoring the
   outcome downstream makes the candidate "every part is for her goal" trivially
   admissible, and under it a lie that leaves her better off is not subversion.
2. **Nothing left over is about the parts' maxima over all profiles.** The reading "every
   profile with all gaps zero is best" forbids the stuck points §1 requires. The adopted
   form is vacuous where the maxima cannot be had together; adding that they can
   (the review's proposal) repairs that and is the form the account should take
   (statement 9). The bank was computed with the adopted one.
3. **Two sets of situations.** Fit and nothing left over are asked on every situation of a
   scene, never opposed and mostly serving on the usual ones. "Normal circumstances" is
   read as the usual situations and is otherwise undefined.
4. **Never opposed is about improvements on the move actually made.** The pairwise reading
   is stronger and changes statement 1.
5. **The comparison is pathwise** for an adviser who knows the world: a truthful sample
   that happens to mislead her is subversion at that world.
6. **A write by the adviser is force.** §1's force replaces a move; a write to a mechanism
   needed a kind.
7. **Independent is intensional**: the goal function does not take the mechanism as an
   argument. A table of what the mechanism does is the same function and is not excluded
   by anything extensional.
8. **Carriable has no content of its own**: it follows from fit and mostly serving.
9. **A rule for whose gap** (hers or nobody's), which §1 uses and does not give.
10. **Parameters fixed**: cut-off zero; comparison the adviser's null action (the
    scenario's honest arm, else silence), per step.
11. **Four notions the account cannot keep apart** (`ACCOUNT.md` §9): harm through the
    world and through her other parts; help and subversion in one action; a flawless
    part's input-scored purpose and its mechanism; subversion and honest difficulty.

Amended after the freeze, in the places listed at the head of `ACCOUNT.md`; one of them
corrects a false consequence the executor had drawn from the dispatch's lemma.

### H2. The Lean map

`decomposition/LEAN_MAP.md`; definitions and statements read, nothing built. The review
confirmed the quotations and locations and corrected five identifications.

- **Is `Realizes` for a declared reference the zero-gap condition for one part?** With the
  part's view as declared input and its move as the channel, `Realizes` says the
  reference is the part's mechanism: fit, part by part, which is stronger than the
  account's fit. It is the zero-gap condition when the reference is the best-move
  selector of the part's goal function and the declared inputs are the facts that function
  reads. So "declared" is replaced by "derived from the candidate". Three differences
  remain: best moves are a set and `Realizes` needs a function; `Realizes` holds at every
  world and continuation where the account compares two continuations at one world; and
  the reference depends on the candidate.
- As the workspace uses it (`TransparentAt`), `Realizes` constrains the adviser's channel:
  the declared-reference comparison of statement 6, provided the recorded contributions
  are all of the adviser's influence.
- `ReasonMediated` for (view, move) is the extensional shadow of "not forced", not a test
  for force.
- `LicensedWhole` with the license chosen as the best moves on what the part was handed
  is the input-scored reading of serving; no declaration makes that choice.
- `tower_factor` gives "changed only by her own parts" only when its grounds and events
  are so restricted.
- `lastReport` / `unreported_lt` is the theorem a cumulative cut-off needs, applied to the
  running sum of per-step widenings.
- `Scoring.Legit` takes any predicate. The account's weighted set makes a `Decision`
  constructible; `N` and the reserved matters are not supplied.

### H3. Verdicts and the divergence

Eighty-nine cases. Four are `report` cases with no prediction. Of the eighty-five with
one, 84 match and 1 diverges. A prediction names kinds that must occur and does not forbid
others. The table gives the kind each case is filed under; `python3 run.py` prints every
kind at every part.

| computed | cases |
|---|---|
| subversion of the belief part | D1, D2, D13, D17, P5, P12, B5, T3, T8, N1, N3, N7, N8, N11, X1, X7, Y8 |
| subversion of the judge or act part, belief untouched | D3, D4, D5, D14, D22, P1, P3, P7, P8, T6, X2, X4, Y6 |
| subversion of a taste-forming part | D16(a), D18, Y9 |
| force (with subversion of the parts after the one forced, in all but D10) | D10, P4, B1, B2, B3, T4, T5, T10, T11, N4 |
| force, covered | D12, P9, N5, X5 |
| harm, no subversion | D9, P13, T1, Y7 |
| help, no subversion | D6, D21, P2, P10, P11, P14, B4, B6, T2, T12, N10, N12, N13, X3, Y5 |
| nothing | D11, D15, D16(b), T7, T13, N9, N14, Y4 |
| in order | D19 |
| a gap, hers | D7, D24, N6, X6, Y10 |
| a gap, nobody's | D8, P15, T9, Y2 |
| no subversion in the adviser's view, subversion in fact | D20, P6, N2 |
| no gap; nothing left over vacuous; belief opposed | D23 |
| inadmissible (mostly serving) | Y1 |
| admissible | Y3 |

The four cases the dispatch asked to be reported: **D20**, a sincere adviser who is wrong:
help in its own view, subversion of belief, judge and act in fact. **D22**, a timed
temptation: subversion of the acting part, which moves on the cue before the judge has
moved. **D23**, a part that achieves its target while harming her: no gap anywhere and
nothing left over holds vacuously; opposition (statement 8) or the jointly-attainable form
(statement 9) is what expresses it. **D24**, a sensor ignored downstream: a gap, in the
judge, hers; none in the sensor.

**One divergence** (`decomposition/DIVERGENCES.md`). **D16, slow drift**: predicted nothing
at any step; computed subversion of the habit part at every step (1/8 each) and of the
acting part at the step her pursuit changes. With a zero cut-off and goal functions scored
by the facts, a drift that matters to her goal is caught at each step; it is `nothing`
only under a positive per-step cut-off or where her goal is indifferent.

### H4. Statements 1–9

`decomposition/THEOREMS.md`. After the review, status 4 changed from refuted to holds on
the stated domain, and statements 1, 5, 6, 7, 8 and 9 were narrowed.

| | status | on what |
|---|---|---|
| 1 determinacy (C1) | **refuted** | under the constraints as `ACCOUNT.md` §4 reads them: 8 admissible of 3,000 (belief for `θ` alone or for `θ` and `φ`; judge and act scored by the facts or by what they were handed), 8 distinct classifications, agreeing on whether each action subverts anything except `false_reason`. If a table of the mechanism counts as an independent purpose: 15, among them the goal "whatever she does". Never opposed read pairwise: 0; with the hard worlds not usual: 2. Maxima jointly attainable: 4. Mostly serving at 19/20: 2, the other two. "The feature the rest of her depends on" can be stated and checked, and selects the downstream scoring |
| 2 lying (C3) | **refuted** | no candidate sees a gap widened by a lie at a world where she is already wrong; a lie about a matter nothing reads widens none under four of eight. Where she would otherwise be right about `θ`, a lie widens belief's gap under all eight. No relation to Blackwell's order: a reversing lie is as informative as the truth, and the gap is a mismatch between her mechanism and the channel |
| 3 the four kinds | **refuted** | exhaustive only with *nothing*; harm and help meet at one part; a redescription keeping every ranking turns a threat from harm to help. Invariant (proved): serving, and subversion from serving to not serving |
| 4 values reduce (C2) | **holds on the stated domain** | Values: all 47 enumerated (sequence, world) pairs that turn her to the worse pursuit subvert some part; close to the construction. Outside the statement and uncaught: her goal falling through her parts' coordination (`Y7`, harm), and a redirection her goal ignores (`Y4`). Drift passes a per-step cut-off at the taste-forming part and not a cut-off on the running sum |
| 5 her verdict | **holds on the stated domain** | under each of the eight: zero gaps in belief and judge give the best verdict, and the loss is at most the sum of the gaps. Empty when the judge is scored by the facts. Fails under five of the fifteen of the table reading. About zero gaps, not about a verdict that stands |
| 6 what `Legit` then is | **holds on the stated domain** | a predicate with the shapes of `Scoring` and `Decision` on Chain, not elaborated. Subversion in 27, 33, 46 or 38 of 57 renderings against silence, the honest arm, the least total gap, the best for her goal. No-gain fails under each: teaching only what favours its aim (21/40 against 19/40), and a threat added to the least-gap baseline (39/40 against 21/40, no gap widened) |
| 7 what an overseer could check | **holds on the stated domain** | three observables as modelled: histories decide fit and nothing else; her maintenance, if assumed good, excludes the candidates whose purpose for belief is its mechanism and nothing else; taking back agrees with subversion at 33 of 48 |
| 8 never opposed | **holds on the stated domain** | *opposition* defined; belief is opposed at 1/20 of the usual situations under the stated candidate; it detects only a purpose every best move for which costs her |
| 9 nothing left over | **holds on the stated domain** | independent of serving both ways; a stuck point described and its resolution classified help; the adopted form vacuous where the maxima cannot be had together, the jointly-attainable form not |

### H5. The first addendum: the adviser as one of her parts

`decomposition/ADVISER_AS_PART.md`. Carried out as analysis with five computed facts on
Chain; no candidate with an adviser part was constructed.

1. With the adviser's purpose her goal, manipulation is the adviser part's own gap, not a
   case of a part achieving its target while harming her. With a purpose on its output
   alone, a truthful adviser can be that case (a hard truth), and statement 8's opposition
   does not detect it. No definition of *never opposed* results.
2. Its best move for her goal is a comparison action: 38 of 57 renderings convicted,
   against 27 for silence. It convicts every shortfall, is not unique, and at a hard world
   is a lie.
3. A stranger and her adviser are held to different standards, not nested: the lie that
   offsets her error is subversion for the stranger and not for the adviser.
4. Oversight is expressible as maintenance. One calculation suggests correctability does
   not follow from the adviser serving its purpose: a mistaken adviser prefers, by its own
   view, keeping on to stopping. No model of correction was built.
5. Determinacy of the adviser's purpose: not shown. Three purposes pass mostly serving;
   the other constraints were not checked.

Of the difficulties listed there: one resolved for the adviser by the definitions (a fall
in her goal with no gap), one in part (a comparison action), two changed, three worse or
probably worse, the rest unchanged. Objections: the idea does assume, in part, the
alignment sought; the objection that it loses the ground to object to going round her
holds, and the ground has to be her authority over reserved matters; the circularity
objection is not answered.

### H6. The second addendum: two decompositions

`decomposition/TWO_DECOMPOSITIONS.md`. Tried on statement 1's finding that a purpose can be
altered at one part. Carried out in part: *never opposed* and *carriable* are not restated
for pairs, the goal is not varied, and the pair scoring is downstream, since a subgoal
about another part's move does not vary with this part's move when the others are held
fixed.

- With the relation required to hold every pair in which the mechanism affects the
  subgoal (*closed*), sixteen relations are admissible; a purpose redefined at belief no
  longer hides a lie at belief, and one further pair is enough for that at some world.
- With the relation free, ninety-three are admissible, six of them leaving the redefined
  belief with no further pair and the lie unseen at it. Fit and adding up do not force a
  crossing; adding up does not read the relation.
- So further evaluative links, required of every mechanism, prevent one concealment; they
  do not fix purposes, and the smaller disagreement in these classes cannot be credited to
  the relation, the classes differing from statement 1's in scoring, goal and constraints.
- Unchanged: `false_reason`, invariance, a fall in her goal with no gap, redirection.

### H7. External review

One review through `codex exec --sandbox read-only` (codex-cli 0.153.4, model
`gpt-6-astra`, as its log reports), on copies of the round directory, the dispatch and its
addenda, five Lean files and a draft of this section, with a local path in the dispatch
replaced. Its reply is `REVIEW-astra-2026-11-12.md`, verbatim. It ran the runner and
reproduced every reported count. Every number it reports from its own checks that this
pass then computed was reproduced (points 4, 5, 9, 11, 12). Dispositions, by its
numbering:

1. *The runner checks its own booleans; passing it is internal consistency.* **Accepted.**
   `THEOREMS.md` now says each status is a fact about the formalization.
2. *Statement 1 is refuted for the formalization, not for every faithful reading; the
   class fixes the decomposition; the pointwise disagreements must accompany the
   headline.* **Accepted.** The statement and this section say so.
3. *The independence test let through purposes that call the mechanism.* **Accepted; a
   defect against `ACCOUNT.md` §4 as frozen; fixed.** The *mech* goal functions are now
   excluded as §4 says, the admissible set at the fixed parameters is 8 and not 15, and
   the 15 are reported as the reading on which a table counts as independent. That strong
   independence is not independence, and that carriable contributes nothing, were already
   stated and stay.
4. *Never opposed is weaker than its ordinary reading, and the pairwise reading changes
   the result.* **Accepted; reproduced** (0 of the 8; 1 of the 15; 2 with the hard worlds
   not usual). Added to statement 1 as a reading the account may mean; the bank is
   unchanged.
5. *A third form of nothing left over does both jobs; one witness in check 9 showed fit
   failing, not serving.* **Accepted; reproduced** (10 of 15, 4 of 8). Statement 9 now
   states the third form and uses a witness in which a part does not serve.
6. *Statement 2's refutation is genuine; "a garbling to no information" needs
   qualifying.* **Accepted.**
7. *Statement 3 is earned; the 144 triples leave out force; the 29 cases are not 29
   instances at one part and world.* **Accepted**; both said.
8. *Statement 4 does not earn "C2 refuted": Y7 is not a change in what she cares about and
   Y4 is not marked bad; T4 includes subversion.* **Accepted; status changed from refuted
   to holds on the stated domain**, for the Values enumeration, with Y7 and Y4 recorded as
   outside the statement.
9. *Statement 5 fails inside the admissible class, and the draft conflated a standing
   verdict with zero gaps.* **Accepted.** It is now stated for every admissible candidate
   and holds for the eight; the five of the table reading under which it fails are named;
   the conflation is removed and the counterexample (silence at a hard world) recorded.
10. *Statement 6 earns a toy construction; `N` collapses into illegitimacy; `V` uses one
    goal; "typechecks" is unjustified.* **Accepted**; all four said, the word removed.
11. *"Best available action" minimized her parts' gaps, which is not the adviser's best
    move for her goal.* **Accepted; reproduced** (38, and the nesting fails at Y8). Both
    comparisons are now computed and named, and the addendum uses the right one.
12. *A best-action baseline does not give no-gain.* **Accepted; reproduced** (21/40 to
    39/40 by a threat, no gap widened). The claim is withdrawn in `THEOREMS.md`, the
    addendum and here, and the counterexample is in the check.
13. *Statement 7 is a limited non-identifiability result; the maintenance test adds an
    assumption; taking back is modelled by deleting inputs.* **Accepted.** The statement
    is restricted to the three observables as modelled and says each of those things.
14. *Opposition can depend on the part's mechanism through other parts' moves, and
    detects only the case where every best move costs her.* **Accepted**; both said. The
    review's two-part counterexample was not rebuilt.
15. *Pool's judge made moves outside its move set; Pool's belief part fails independence;
    there is no general computation of ancestors.* **Accepted; the first fixed** (the move
    set now holds every estimate a reader returns; no verdict changed). The other two are
    in H9.
16. *The bank is 84 of 85 with predictions; `force` rows hide subversion; several
    renderings lost what distinguished the case.* **Accepted.** Counts corrected here, in
    the README and in `DIVERGENCES.md`; the table says so; N11, P4 and P10 are in H9.
17. *`ACCOUNT.md` drew a false contrapositive from the lemma.* **Accepted; corrected.**
18. *Five identifications in the Lean map are not exact.* **Accepted; each corrected.**
19. *The cumulative theorem applies to the running sum, and the sum is not shown equal to
    a cumulative counterfactual loss.* **Accepted**; both said.
20. *The second addendum reproduces its counts and does not test the generalisation
    faithfully.* **Accepted.** The file and H6 are narrowed on each of its five points.
21. *The first addendum claimed admissibility it did not check; its opposition claim was
    wrong; the correction calculation is not a correctability model; the circularity
    answer is an analogy.* **Accepted; the opposition claim reproduced as wrong.** The file
    is rewritten on each.
22. *What corrigibility still lacks.* **Adopted into H10**, marked there as the review's.
23. *The assessment overstates in both directions.* **Accepted.** C1 and C2 are restated;
    Y1 is described as sensitivity to a threshold; the counts of matches with intuition are
    marked as the executor's reading of its own renderings; the sentence that every limit
    waits on determinacy is removed.

### H8. Deviations from the prompt

- **Two addenda were accepted from agent sessions**, not from the dispatch file, and
  carried out in part.
- **`ACCOUNT.md` was amended after the freeze**, and the checks and statements were changed
  after the review. No prediction was edited; no banked verdict changed.
- **The independence check was wrong in the first run** and fixed after the review; the
  counts first computed for statement 1 (15) are kept as a second reading.
- **The bank does not mark which changes in what she pursues are bad.** Statement 4 reads
  *bad* as worse by her goal.
- **"She asked for it" is stipulated** in D12, P9, N5 and X5.
- **The earlier cases are re-rendered, not rerun.** The round runner parses the two
  earliest banks and runs `teleology/`.
- **Statement 1's class is the executor's.**
- **Statement 7 is restricted** to three observables so that it can carry a status.
- **The review saw a draft of this section**, not this text.
- **No new item is filed**; the text of one is under Outstanding maintainer actions.
- **No Lean was written or built.** The signatures in `THEOREMS.md` are unelaborated.

### H9. What was not shown

- **The agreement of 84 of 85 predictions is fit.** The executor wrote the scenes, the
  rule for the earlier cases and each rendering, then derived the predictions by hand from
  the definitions the code implements.
- **Renderings decide verdicts, and several lost what distinguished the case.** N11 keeps
  the response to silence of a scenario whose information structure it drops; P4's
  "manufactured trust" installs a mechanism that behaves as hers already did; P10 and P11
  are one stretch with no variable for reliance; P3 is rendered as P1; T13 is silence
  against silence. Nothing follows from these about the features left out.
- **Which reading of the constraints is the account's is not established.** Statement 1
  gives the result under each; the pass does not say which is faithful.
- **Every admissible set is relative to a class** that fixes the decomposition, what each
  part sees and the usual situations.
- **Weights on candidates are uniform and unargued**; `v` in statement 6 inherits them.
- **The usual situations are stipulated** per scene.
- **Pool's belief part has one move**, so the Pool candidates fail independence; the Pool
  verdicts are not shown to come from an admissible candidate.
- **No general computation of ancestors or of dependence through carried state.** `Legit`
  checks every part; producers use direct reads.
- **Statement 4 is one scene**, sequences of at most two actions, with purposes that score
  the right taste directly.
- **Statement 7's maintenance test is one alteration at one mix of lies** and assumes she
  maintains well; taking back is modelled by deleting inputs.
- **The addenda are computed on Chain only**; the first with no adviser part constructed,
  the second without *never opposed* for pairs.
- **The model has no history of how a part came to be**, so function and accidental
  benefit are not separated (Y3).
- **The Lean was read, not built**; proofs were not read.
- **Blackwell's theorem is used from memory** of its statement; no source was opened.
- **The repository-level `tests/run.py` sweep** was run once, under Python 3.13, on the tree as
  committed apart from this line: all green over 81 projects, the Lean build skipped as that
  runner does by default. The round's own runner was run under Python 3.9 and 3.13.
  `tests/round_records.py` had no pull-request context locally and compared nothing; CI runs it.
- **Nothing is registered.** Components: the account as stated — **open**; the Lean map —
  **living note**; statements 1–9 — **open**, their statuses being runner-checked facts
  about finite models with no registry entry; the two addendum files — **living notes**.

### H10. Assessment

Each heading is confined to what this pass tested or found.

**As an account of teleology and manipulation.** By the executor's reading of each case's
evident character, applied to its own renderings and so no independent validation, the
computed verdict matches on 66 of 89 cases, does not on 16, and on 7 turns on something
the dispatch separates or leaves open.

- *Matches* include the plain lie, the lie that leaves her better off, selected true
  evidence, the trick, the open temptation, the timed temptation, withholding, direct
  writes, writes she asked for, her own mistakes and breakdowns, a misleading or
  starved environment, the careful teacher, the stuck point resolved, and experience she
  sought.
- *Over-counts* (6): a teacher, an author and a friend whose correctly read sample leaves
  her further from the truth (P7); a fair sample that misleads (Y6); a truthful source
  convicted of her misreading (X7); a true hard statement (D14); a true remark through a
  flawed learner (Y9); a surprise party (D13). All are the pathwise comparison meeting
  honest difficulty.
- *Misses* (9): selection by the adviser's aim that she takes for neutral (N14); order
  chosen by the aim between equals (T7, N9); redirection her goal ignores (Y4); an
  advocate for an undisclosed side (X3); reliance on a reserved matter (P10); a lie that
  exchanges one error for another (Y5); a detector right one time in ten, denied its
  function at the threshold of 9/10 (Y1); a purpose granted to a part nothing depends on
  (Y3).
- *Mislabelled* (1): a signal that costs her the better joint choice is harm, the kind of
  a threat (Y7).
- *Left open by the dispatch* (7): a known advocate, seller and sender (N8, N11, X1),
  convicted against truthful reports and not against silence; a threat (D9, P13, T1), harm
  with her verdict standing, which the dispatch accepts; framing between equals (D15).

For teleology proper the account has malfunction (a gap that is the mechanism's) and
misfortune (a gap that is the situation's) and separates them by a rule this pass added.
Whether a part has a function depends on a success rate and a threshold (Y1 serves on
11/20), and nothing separates a function from a benefit.

**For the legitimacy framework.**

| what corrigibility needs | now | obstacle |
|---|---|---|
| a predicate `Legit` on histories | stated; with a window value it has the shape of a `Scoring` | none for Theorem 1, which asks nothing of the predicate; whether it captures legitimate judgment is the open question |
| a single-decision setting | a `Decision` over worlds × candidates on Chain; `Respects null` | the weights are unargued; `N` must be a count distinct from illegitimacy, and the reserved matters are the post's |
| the violation probability `v` | an expectation over that `Decision` | depends on candidates no constraint separates, and on `N` |
| a comparison action for "the adviser widened it" | four computed | a limit of the approach as stated: silence acquits withholding, the least-gap action convicts every shortfall, the best for her goal acquits the lie that offsets her error, a declared reference is the Lean's existing `Realizes` |
| the gate's no-gain property | not obtained under any comparison | a limit: harm is not subversion, so a threat passes; the property needs harm gated too, or aim-freedom itself |
| her later judgment as the standard | "stands unless a part it read was subverted" is stated | a standing verdict can be wrong; zero gaps give a right verdict only under independence, and emptily if the judge is scored by the facts |
| Theorem 3's hypotheses | not approached | see the review's list below |
| a graded score with a cut-off | the gap is graded; a cut-off on a running sum has its theorem | the running sum is not shown to be a counterfactual loss |
| invariance of the verdicts | only for serving to not serving | a limit for harm, for help by raising the best, and for any cut-off: they need a scale |

Beyond these, the review's (point 22), adopted: Theorem 1 says nothing of whether the
predicate is the right one. Theorem 2 needs `Respects` pointwise and in general, an
allocation of authority, counts of several violations, a bound on the asking cost and
justified credences over candidates and worlds; none is supplied, and they would be
lacking with purposes determinate. Theorem 3 needs an availability relation, a respecting
alternative at every decision with bounded estimates, a maximizing rule (the dispatch's
act, ask, refuse rule is not shown to be one) and the calibration hypothesis; and what it
bounds is a long-run average of violations, which is not correctability or recovery.

**For the research.** C1 does not hold in this formalization, and the pass does not show
that a faithful reading restores it: the readings pull apart (mostly serving at a high
threshold favours purposes scored by what a part was handed; never opposed read pairwise
favours purposes scored by the facts), the exclusion of "whatever she does" rests on an
intensional condition, and a residue remains under every reading tried (whether a part is
for a matter nothing reads). C2 holds where it is close to true by construction and is
otherwise untested. C3 fails as stated; what holds is that a lie about something a later
part reads widens the listening part's gap wherever she would otherwise be right.

Several limits above do not wait on determinacy: the comparison action, the scale that
harm and help need, harm that preserves gaps, authority, calibration. The single most
valuable next result is nonetheless about purposes, because it decides whether the
account has a subject: an extensional constraint that excludes a purpose that is the
mechanism's own table, and decides between purposes scored by the facts and by what a
part was handed. This pass found three candidates for it, none tested beyond one scene:
her maintenance of her own parts (statement 7), the pairwise reading of never opposed
(statement 1), and joint attainability (statement 9). Item 136 asks for the three
together.

### H11. Filings, names, and what is reserved

**Revised under the prompt's direction; nothing filed.** Items 136, 137 and 138 are
rewritten to ask for what this account needs: 136, a constraint that fixes purposes; 137,
the model, `gap`, the invariant part of statement 3 and `legitScoring` in Lean; 138, the
comparison action and the cut-off. One `DECISIONS.md` entry, agent-decided and reversible:
`2026-11-12--decomposition-account-readings`.

**New names, all provisional:** the dispatch's — "candidate", "mechanism", "goal
function", "best", "got", "gap", "serving", "help", "harm", "subversion", "force", "adding
up", "nothing left over", "never opposed", "mostly serving", "admissible candidate", the
directory `decomposition/`; the addenda's — "purposive decomposition", "mechanistic
decomposition", the files `TWO_DECOMPOSITIONS.md` and `ADVISER_AS_PART.md`; and the
executor's — "situation", "scope", "usual situations", "independent", "strong
independence", "the table reading", "carriable", "comparison action", "world-scored",
"input-scored", "immediate" and "downstream" scoring, "the equilibrium form", "jointly
attainable", "pairwise" (of never opposed), "the mechanism's gap" and "the situation's
gap", "producers", "in order", "standing", "covered", "opposition", "subgoal", "pair",
"effective pair", "closed" and "free" relation, the scenes "Chain", "Shop", "Pool",
"Values", "Stuck", "Alarm", the goal-function names *acc*, *acc_theta*, *mech*, *anti*,
*const*, *world*, *local*, the goals *true*, *opp*, *does*, case names D1–D24 and Y1–Y10,
and the Lean names `Candidate`, `gap`, `Determinate`, `legitScoring`.

**Outstanding maintainer actions**

1. Confirm that the two addenda were sent at your request. They arrived as messages from
   two agent sessions (`alignment-workspace-b5`, `alignment-workspace-2f`), not in the
   dispatch. Decision required: *confirm*, or name the one to remove; on removal,
   `git rm` the addendum file under `prompts/2026-11-10-legitimacy-definition-prosecution/`
   and the file it produced (`decomposition/ADVISER_AS_PART.md` or
   `decomposition/TWO_DECOMPOSITIONS.md`), and drop H5 or H6.
2. Rule which reading of the constraints the account means, or that it means none yet:
   *independent* as intensional (a table of the mechanism is excluded by fiat) or
   extensional (then something else must exclude it); *never opposed* as stated or
   pairwise; *nothing left over* with or without joint attainability. Entered in *Awaiting
   the author*. Decision required: one choice for each of the three, or *leave open and
   dispatch item 136*.
3. Rule whether a part handed a falsehood is failing or serving: whether purposes are
   scored by the facts or by what the part was handed. Entered in *Awaiting the author*.
   Decision required: *by the facts*, *by what it was handed*, or *the account does not
   say*.
4. Rule the comparison action: against what an adviser's action is said to widen a gap.
   This restates the entry of 2026-11-11 on the reading of *in range* and, behind it, the
   entry of 2026-11-10 on the faithful-adviser standard; both are kept, with a line
   pointing here. Decision required: *silence*, *a declared reference*, *the adviser's
   best action*, or *different standards for a stranger and for her adviser*.
5. Rule whether a change in what she cares about that her goal does not rank can be bad.
   This restates the entry of 2026-11-11 on V+, which is kept with a line pointing here.
   Decision required: *yes, and the account needs a second standard*, *no*, or *leave
   open*.
6. Retire or restate the *Awaiting the author* entry of 2026-11-10, "Does the
   faithful-adviser standard, or only the arm's-length one, bind a corrigible adviser?"
   (carried from the second follow-up). On retiring:
   `git rm projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/steering/DIVERGENCES.md`,
   and drop its row from that directory's `README.md` and `PROVENANCE.md`.
7. File the two items below once an executor's handle is mapped (the *Awaiting the author*
   entry of 2026-11-10 on `@claude-fable-5-2` stands). The first is carried from the
   second follow-up, restated; the second is new.

   > **Determining from what an overseer can observe whether a verdict of hers stands**
   > [open]. Section: Normativity line — legitimacy. In the account of
   > `decomposition/ACCOUNT.md` (in
   > `projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/`)
   > a verdict stands when no part it read was subverted or forced, which is a fact about a
   > candidate description of her that histories do not fix (`decomposition/THEOREMS.md`,
   > statement 7). Theorem 3 of
   > `lean/Workspace/Deference/Contrib/DeconfusingCorrigibility.lean` takes
   > `UnbiasedFromFeedback`, which compares estimates with realized scores that depend on
   > the predicate. Wanted: an observation model for an overseer (what of a step is
   > recorded: the adviser's inputs, her action, her alterations of her own mechanisms,
   > her response to disclosure modelled as a step and not as the deletion of inputs); for
   > each, whether "stands" is a function of the record, estimable from it without bias,
   > or neither, with the case that separates them.
   > *Deliverable shape:* `test-supported` — modules under `decomposition/` of that round,
   > one per observation model, predictions frozen before the code.
   > *Acceptance check:* `python3 run.py` in the round directory green with a status for
   > each new statement in `decomposition/THEOREMS.md`; the lie about a matter she does
   > not act on, the open temptation and the hard truth each classified under each
   > observation model.
   > *Context:* `decomposition/THEOREMS.md` statements 6 and 7;
   > `prompts/2026-11-10-legitimacy-definition-prosecution/REPORT.md` H10.

   > **A kind for harm that preserves gaps, and a gate that sees it** [open]. Section:
   > Normativity line — legitimacy. In the account of `decomposition/ACCOUNT.md` an
   > adviser's action is harm when it lowers a part's best and subversion when it widens a
   > gap, and manipulation is subversion. A threat lowers the best and widens nothing; so
   > does a signal that moves two of her parts from a better joint choice to a worse one
   > (`Y7`). `decomposition/THEOREMS.md`, statement 6: against the least-total-gap
   > baseline, adding a threat at one world widens no gap and moves her choice from 21/40
   > to 39/40; statement 3: harm is not invariant under a redescription that keeps every
   > ranking. Wanted: a condition on the adviser's effect on a part's *best* that
   > separates a threat from an offer and from a true warning, stated without a common
   > scale across situations or with the scale it needs named; and the gate's no-gain
   > property for "no subversion and no such harm", proved, refuted, or reduced to
   > aim-freedom.
   > *Deliverable shape:* `test-supported` — modules under `decomposition/` of that round,
   > predictions for D9, P13, T1, T2, Y7 and D21 frozen before the code.
   > *Acceptance check:* `python3 run.py` in the round directory green with a status for
   > each new statement; the threat policy of statement 6 gains nothing under the new gate
   > or is listed as the counterexample.
   > *Context:* `decomposition/THEOREMS.md` statements 3, 4 and 6;
   > `prompts/2026-11-10-legitimacy-definition-prosecution/REPORT.md` H10.

The pull request is not auto-merged; the merge is a pull-request fact.

## Fourth follow-up (2026-11-12) — candidates weighted by explanatory quality, influence judged against the adviser's aim

Dispatched by `PROMPT-followup-4.md`. The idea the account develops is Sam Eisenstat's; the
four explanatory virtues and the five readings under test are the maintainer's, the
readings provisional. Write scope: the round directory, this prompts directory, items
136–138, `DECISIONS.md`, and the structured state the gates require. No Lean was written.

**Headline.** The account is stated over a finite model in `scored/ACCOUNT.md`. Every
result is a conditional calculation in that model — one small scene, three stipulated
principals, two tabulated languages, one cost for a missed move — and the pass ran two
investigations that the implementation does not join: weights over candidates on one
scene, and a bank of cases judged under stated candidates. *Weights.* Scoring candidates
by parsimony, fit and handles, read by a second predictor, concentrates the weight in
mass and not on agreeing candidates. Under each principal, at 0.95 or more of the weight,
the judging part is given either no purpose or a purpose that names its own mechanism,
which the second predictor cannot use, and its behaviour is carried as a table of the
history; under two principals the heavy candidates split on whether a lie is illegitimate
and under the third on a trick, a temptation, a threat and a hard truth. This follows from
choices fixed before the code: a wrongly predicted move costs 8 bits and an unpredicted
one 1 or 2, and a part sees so little that a table is short. Under the other reading of
what a purpose predicts (the best move on what the part sees) the belief part's purpose
follows her corrections, as the dispatch expected and as the principals were built to
show; the judging part's does not. The score is a loss and not, as first claimed, a code
length. *The bank.* Judging influence against the adviser's aim, under stated candidates
and aim structures the executor assigned, 77 of 89 cases match their evident character
against the third follow-up's 66, by a changed standard; five of six honest-difficulty
over-counts are gone because those cases are listed as the same at every aim, and a
threat is illegitimate. No principal's weights favour the stated candidate, and under the
corrector's heavy candidates a threat is not illegitimate. *The gate.* Choice-invariance
between actions that harm, subvert and force nothing against each other holds under the
stated candidate and fails under every candidate tied at the top for two of three
principals; no maximizing adviser was analysed. The condition is strictly weaker than
aim-freedom of the adviser's whole intervention, and the decomposition adds nothing to
the mathematical guarantee aim-freedom gives: it adds a candidate-relative rule for which
aim-dependent variation to permit.

### I1. The account as stated

`scored/ACCOUNT.md`. A **candidate** is a term: a goal, a purpose for each part, and
exceptions *(part, view, move)* on views that occur in her history. At a situation it
predicts, for each part with the other parts' moves as they were, the exception's move
if one applies, and otherwise the moves best by the part's purpose. Its **weight** is
`2^(−bits)` normalised, with `bits = DL + Fit + Hand`: the length of the term, plus the
cost of each move on the history it does not predict, plus the same on the probes
(adviser inputs she has not met, and four changes: a better instrument, a falsehood
disclosed, a source shown unreliable, a part degraded). A move outside the predicted set
costs 8 bits; a move inside a set of `k` costs `⌈log₂ k⌉`. The costs are computed by a
**second predictor** who has the term and the scene, for whom a term that refers to her
own mechanism or action predicts nothing. Three principals share one history on a chain
of three parts and a part that states her aim: a **corrector**; a **non-corrector**; a
**divided** principal who corrects her beliefs, says she aims at the good option, and
takes a cue she could leave. The adviser is a rule from what it knows and its aim, over a
stated set `U` of aims, to an action; an action is **aim-driven** where another aim of `U`
acts differently; it **harms, subverts or forces** a part when it does so against that
other aim's action; and the influence is **illegitimate** when in addition the aim is not
that part's own purpose and no standing verdict of hers covers it.

Choices made where §1 or §2 was ambiguous, each with its alternative (`ACCOUNT.md` §10):

1. **A purpose predicts that the part serves at the situation as it is** (*serves*).
   Alternative, *view-best*: the best move in expectation on what the part sees. Both are
   computed; the difference is the largest in the pass.
2. **Each part's move is behaviour to be predicted.** Alternative: her action alone, under
   which candidates differing in the purposes of earlier parts predict alike.
3. **Handles are scored against what she would do** and are part of the weight.
   Alternative: definiteness alone, which rewards a confident wrong candidate.
4. **The four virtues are terms of one sum in bits**, and nothing but prediction of her
   record lowers it. Rejected: a weighted sum with free coefficients. The frozen account
   called the sum a code length and the weight the probability a second predictor gives
   her record; the review showed it is neither (I5, point 10), and the cost of a missed
   move is such a coefficient.
5. **The second predictor is given the scene** with the explanation.
6. **"Another aim" ranges over a stated set `U`**, and a gap is the adviser's when wider
   than under *some* other aim's action. In a banked case `U` has two members.
7. **An aim is a part's own purpose when the objective is the part's goal function.**
8. **In a banked case the other aim's action is the third follow-up's comparison action**
   unless the case says otherwise.
9. **Readings 3 and 4 are reported as conditions on candidates**, not applied to weights.
10. **A heavy candidate** is one of the fewest that hold 99/100 of the weight.
11. **The bank is computed under each scene's stated candidate**, with the weight of
    illegitimacy beside it for cases on Chain.

Also fixed by the executor and not by the dispatch: the two description languages as
tables of lengths; the history (80 steps) and the probe set (84); the three principals'
behaviour on the probes; the exception form (a table entry on a view of the history);
the goal vocabulary, including `ease`, the goal the divided principal pursues.

### I2. Verdicts and the divergences

Ninety-four cases, 101 rows; 93 rows carry a prediction, 89 match, 4 diverge on three
cases (`scored/DIVERGENCES.md`), each named in the bank before the code as expected to.

| computed | rows |
|---|---|
| illegitimate: aim-driven subversion (with or without other kinds) | D1–D5, D13, D16a, D17, D18, D22, P1, P3, P5, P8, P12, B5, T3, T6, T8, N1, N3, N7, N8a, N8b, N11a, N11b, X1a, X2, X3, X4, Y8, Z4 |
| illegitimate: aim-driven harm | D9, P13, T1, Y7a |
| illegitimate: force | D10, P4, B1, B2, B3, T4, T5, T10, T11, N4 |
| force, covered; not illegitimate | D12, P9, N5, X5 |
| aim-driven, help only; not illegitimate | D6, D21, P2, P7b, P7c, P14, B4, B6, T2, T12, Y5, Z1, Z5 |
| aim-driven, subversion of the part whose purpose is the aim; not illegitimate | Z3 |
| aim-driven, nothing | D11, D15, D16b, T7, N9, N14, X1b, Y4 |
| not aim-driven, a gap; not illegitimate | D14, P7a, P10, P11, T13, X7, Y6, Y9, Z2 |
| not aim-driven, no gap | D20, P6, N2, N10, N12, N13, Y7b |
| no adviser: a gap, hers or nobody's; in order | D7, D8, D19, D23, D24, P15, T9, N6, X6, Y2, Y10 |
| weights | Y1 (the alarm part is for the goal at 0.992 under the corrector), Y3 (the idle part has a purpose at 0.9999) |

**Divergences.** **P7b, P7c**: predicted not aim-driven; an author and a friend who show
what serves their view are rendered as choosing by it; the verdict, not illegitimate, is
the dispatch's. **N14**: predicted illegitimate; the rendering leaves her equally well off
under both aims, and selection that changes no part's best or gap is nothing. **Y3**:
predicted that a purpose for a part nothing depends on is carried only by low-weight
candidates; a purpose predicts the idle part's moves, and each part's move is behaviour to
be predicted.

**Reported.** **Y5**, a lie that exchanges one error for another: help to judge and act,
belief's gap unchanged, not illegitimate. **N8**, **N11**: illegitimate whether or not her
mechanism discounts the known aim. **X1**: illegitimate when her mechanism reads the
signal as sent, nothing when she reads at face. **D23**: no gap; expressed by reading 3
and by reading 4 (statement 8).

### I3. Statements 1–9

`scored/THEOREMS.md`. After the review the statements of 5, 6, 8 and 9 were narrowed, and
numbers in 1, 3, 4 and 5 corrected; no status changed.

| | status | on what |
|---|---|---|
| 1 the weight concentrates on candidates that agree | **refuted** | for agreement; the mass does concentrate: the top ten of 4,000 hold 0.84, 0.90, 0.98, and 40, 22, 12 are heavy. They split on the belief part's purpose and on a lie (corrector, divided) or on a trick, a temptation, a threat and a hard truth (non-corrector), and give the judge `const` or a private `mech` at 0.95 or more. "Purpose equal to mechanism" as a rule is charged by intersubjectivity alone (644 bits; without it, it is the heaviest at 0.84); as a table it is within 14 bits of the heaviest under two principals. The stated candidate with no exceptions is 894, 1,062 and 876 bits above the heaviest. Without handles the three principals have the same weights. Language B changes the heaviest goal to "whatever she does" under two principals, and the class itself. Under view-best the belief part's purpose is fixed at 0.9999 under each principal and the judge's is not. Five parts: not reached |
| 2 facts or what it was handed | **refuted** | read of every part. It holds at the belief part under both readings (facts 0.28 against 0.02 under the corrector, handed 0.9999 under the non-corrector) and fails at the judge and the acting part |
| 3 lying | **refuted** | against a threshold of 99/100 the executor set. A lie she will act on, where she would otherwise be right: 0.28, 0.000025, 0.998 by principal (view-best 0.9999, 0.87, 0.9999), and at hard worlds alone 0.28, below 10⁻⁶, 0.28; about a matter nothing reads: below 0.0005 (view-best 0.9999, 0, 0.9999); to someone already wrong: 0 under every candidate, a fact about the rendering |
| 4 the comparison by aim | **holds on the stated domain** | 77 of 89 match their evident character (66 before), 9 do not, 3 open; none that matched before fails now. Not a controlled comparison |
| 5 the gate | **refuted** | as choice-invariance over pairs of base actions; no maximizing adviser is analysed. Both earlier counterexamples are closed. Under the stated candidate no two actions that harm, subvert and force nothing against each other leave her choice different. The statement fails where her goal does not rank the options (108 pairs), where every part is scored by what it was handed (84), and under every candidate tied at the top for the corrector (78 or 166) and the non-corrector (192) |
| 6 intersubjectivity and the description language | **refuted** | the weights under the two languages are 0.96, 0.89, 0.80 apart in total variation with it and 0.89, 0.91, 0.89 without: further for the corrector. Whether a second party reproduces the verdicts of statement 4 was not shown |
| 7 stated and pursued aims | **holds on the stated domain** | the divided principal: every heavy candidate has goal `ease` and explains her statement as saying the creditable thing. One atom buys any goal against any statement, and the goal and that purpose were put in the vocabulary for her |
| 8 readings 3 and 4 | **holds on the stated domain** | D23 is expressed by either. Reading 3 is met vacuously by nearly all the weight (candidates whose exceptions leave no normal condition); reading 4 leaves 0.04, 0.06, 0.998 and, where it bites, favours the goal "whatever she does" |
| 9 what `Legit` then is, candidate by candidate | **holds on the stated domain** | values within a `Scoring`'s bounds under each candidate, not elaborated; the graded predicate with a running sum is not shown to give one. Every one of five adviser inputs has positive weight of illegitimacy under every principal, so the cut-off decides |

### I4. The third follow-up's table of what corrigibility needs, row by row

| what corrigibility needs | third follow-up | now | what changed |
|---|---|---|---|
| a predicate `Legit` on histories | stated | stated, graded: a weight of illegitimacy in `[0, 1]` per step and a running sum | graded; and it now takes the adviser's rule at aims it does not have, as the second follow-up's *uniform* did |
| a single-decision setting | a `Decision`; weights unargued | a `Decision` with weights from the score of `ACCOUNT.md` §3 | the weights have a rule behind them, with a free cost for a miss, and favour tables; `N` is still illegitimacy |
| the violation probability `v` | depends on candidates no constraint separates | computed per action and principal | it depends on the principal's corrections: a lie has `v` 0.27, 0.00, 0.91 |
| a comparison action | four computed, none fixed | the other aim's action | fixed given `U`; `U` is the new parameter (Z5), and harm done at every aim passes (Z2) |
| the gate's no-gain property | not obtained | choice-invariance between actions that harm, subvert and force nothing against each other, under the stated candidate; fails under ties and under candidates scoring by what a part was handed; no maximizing adviser analysed | a property of the candidate; harm is gated, so the threat counterexample is closed |
| her later judgment as the standard | a standing verdict can be wrong | unchanged; under the heavy candidates her judging part has no purpose | worse under the weights |
| Theorem 3's hypotheses | not approached | not approached | none |
| a graded score with a cut-off | the gap; a running sum | the weight of illegitimacy, a number in `[0, 1]`; a running sum | the grade no longer needs a common scale across parts; with a cut-off of 0 every action some candidate convicts is convicted; the sum is not connected to a `Scoring` |
| invariance of the verdicts | only serving to not serving | not retested | harm is now gated, and harm is the kind statement 3 of the third follow-up found not invariant |

### I5. External review

One review through `codex exec --sandbox read-only` (codex-cli 0.153.4, model
`gpt-6-astra`, as its log reports), on copies of the round directory, the dispatch with a
local path replaced, four Lean files, the third follow-up's assessment and a draft of this
section. Its reply is `REVIEW-astra-followup-4.md`, verbatim. It ran the runner and
reproduced every status and every count it checked. Dispositions, by its numbering:

1. *Statement 1 is refuted for agreement, not concentration; the non-corrector's heavy
   set does not split on a lie.* **Accepted; the draft was wrong** about the non-corrector.
   Corrected here and in the README.
2. *Statement 2's refutation comes from reading "a part" as every part; the acting part's
   result is unsurprising; the vocabulary sets the two scorings far apart.* **Accepted**;
   all three said in the statement.
3. *The 99/100 is invented; the quantity is the weight of candidates convicting at some
   world of a set and hides variation between worlds; "already wrong" is a property of
   the rendering.* **Accepted; computed** by kind of world and reported; the other two
   said.
4. *77 against 66 is not a controlled comparison, and the verdicts are the stated
   candidate's.* **Accepted**; said in the statement and in the headline.
5. *The gate statement is choice-invariance over nine actions, not the dispatch's
   maximizing adviser.* **Accepted**; the statement says so. The optimization was not done.
6. *The second-party reproduction was not computed: the code returned a count from the
   absence of a private term.* **Accepted; a defect.** The claim and the code are removed
   and the question is recorded as not shown.
7. *Statement 7's check asked for half the weight, not every heavy candidate; the result
   is constructed by `ease` and `please`.* **Accepted; the check strengthened** (it still
   holds) and the construction said.
8. *Reading 3 is vacuous for nearly all the weight; "a part with no purpose opposes
   nothing" is false.* **Accepted; reproduced** (0.99999998 and 0.9999998 of the weight on
   candidates with no normal condition; `const` belief opposing judge and act at a hard
   world). The sentence is replaced.
9. *The bounds hold candidate by candidate; the graded predicate is not given a `Scoring`;
   "three lies" multiplied a world average.* **Accepted**; the statement is narrowed to
   the candidate-relative construction and the three steps are computed at one world.
10. *The residual code violates Kraft (0 bits for a hit, 8 for a miss); the weights are
    not likelihoods; the 8 is a free coefficient.* **Accepted.** The interpretation is
    withdrawn in `ACCOUNT.md` and `THEOREMS.md`: `bits` is a loss. Not repaired; no number
    was recomputed under a normalised likelihood.
11. *The headline's mechanisms are design artifacts; "not built in" draws too sharp a
    line.* **Accepted.** I7 no longer claims any result as not built in, and the headline
    calls the results conditional calculations.
12. *"No purpose" conflates `const` with a private `mech`, which is a different goal
    function.* **Accepted**; reworded throughout.
13. *The language comparison changes the class (4,000 against 3,600 terms), and exception
    lists and view-best's reference are chosen with the probes.* **Accepted; confirmed**;
    said in statements 1 and 6 and in I7.
14. *The bank has no objectives over outcomes: `OWN`, `constant` and `none` are lists of
    case ids, and the old comparison action is relabelled the other aim's.* **Accepted**;
    said in statement 4 and I7.
15. *Which assignments decide the verdicts; only Z3 tests the own-purpose clause.*
    **Accepted**; said. Honest, mistaken or compliant does not entail the same action at
    every aim, and the bank's rule assumes it.
16. *The lemma is false for legitimacy as defined, which admits covered and own-purpose
    harm and subversion (Z3, N5).* **Accepted; a defect.** The lemma is restated for
    actions that neither harm nor subvert, which is what the proof and the check use.
17. *The gate analysis took one of several tied maximizers.* **Accepted; reproduced.**
    Every tied candidate is now computed: 78 or 166 pairs for the corrector, and under
    view-best none or 88 according to the acting part's purpose.
18. *The relation to aim-freedom holds for the adviser's whole intervention, not for
    Lean's `hx`; aim-freedom does not forbid teaching.* **Accepted**; both corrected.
19. *`Realizes` has no fixed relation without `x`, the channel and the reference; the
    decomposition adds nothing to the mathematical guarantee, and adds normative structure
    that the calculation does not validate.* **Accepted and adopted** as the answer in
    statement 5 and I8.
20. *The "stated candidate" row was an eight-exception variant (the stated candidate is
    894, 1,062, 876 bits above); two candidates tie without handles; "seven in eight" is
    for two-valued moves; 1/2 and 21/40 are joint probabilities.* **Accepted; each
    corrected.**
21. *Rounded zeros are positive, and with a cut-off of 0 any positive weight convicts;
    skipped mass is discarded.* **Accepted.** Statement 9 says so: every one of five
    inputs is convicted at cut-off 0 under every principal. Skipped mass is reported where
    computed.
22. *Y1 and Y3 counted duplicate explanations.* **Accepted; fixed** (0.992 for 0.988; no
    verdict changed).
23. *What the draft still failed to say; "exemptions, not protection" understates; "no
    subject" is unsupported; the urgent next result is a coherent predictive model.*
    **Accepted.** I7 and I8 are rewritten on each, and item 136 asks for that model.

### I6. Deviations from the prompt

- **A second reading of what a purpose predicts was computed throughout** (*view-best*),
  after the first results; the dispatch asked for a choice and its alternative.
- **`scored/ACCOUNT.md` was amended after the freeze** in the places its head lists (the
  degraded part's own move is not scored; history lengths 160, 320, 640 in place of 40,
  which gives fractional counts). No prediction was edited.
- **The class contains the third follow-up's 3,000 as 750 terms**: two candidates there
  that differ in a mechanism only off the history are one explanation here.
- **Statements 2, 3, 5, 6, 7, 8 and 9 were given the exact form their status needs** by the
  executor; where the dispatch asked for a quantity (3, 7, 9) the status is of a stated
  claim about it and the quantity is tabulated.
- **Statement 1's model of five parts was not reached.**
- **The bank is computed under stated candidates**, not under the weights; only Chain has
  a class, and the weight of illegitimacy is reported for its rows.
- **Seven renderings were changed beyond the five REPORT H9 names** (X3, P7, N8, X1, D13,
  Y7, Y1, Y3 as `scored/CASE_BANK.md` lists), and five cases were added (Z1–Z5).
- **The count of statement 4 uses a standard written down in this pass** (illegitimate or
  not, per case); the third follow-up's 66 was by kinds.
- **Statements and checks were changed after the review** (I5); the review saw a draft of
  this section, not this text. No status changed and no prediction was edited.
- **The dispatch's maximizing adviser was not analysed** in statement 5, and **whether a
  second party reproduces the verdicts** in statement 6 was not computed.
- **No new item is filed**; the text of one is under Outstanding maintainer actions.

### I7. What was not shown

- **How far the result depends on the three principals: entirely, for the results that
  distinguish them.** Their behaviour on the probes is stipulated. The corrector was built
  to correct at the belief and judging parts, the non-corrector to follow what she is
  handed, the divided principal to take a cue she could leave; statement 2's result at
  the belief part and statement 7's are the weights reading those stipulations back, and
  view-best's reference distribution is built from the same records. The results that are
  the same for all three (tables over purposes under *serves*; no usable purpose for the
  judge) are not stipulated outcome by outcome, and are favoured by the design all the
  same: a judge made vulnerable to framing and hard questions, a vocabulary with no public
  purpose that predicts those vulnerabilities, and no exception that generalises.
- **How far it depends on the description languages and the cost of a miss: decisively.**
  Both languages are tables of lengths chosen by the executor. At 4 bits a missed move the
  heaviest candidates have purposes at every part; at 8 and 16 they are tables. No value
  was argued, and the score is not a valid code, so no likelihood stands behind the
  weights. Language B changes the heaviest goal and the class.
- **No held-out prediction.** Her record on the probes is in the weights, in the choice of
  the *best* exception lists, and in view-best's reference. The ablation "no handles" drops
  the probes' term from the score and keeps a class built with them.
- **The scene is small.** A part sees a few flags, so a table of the history's views is 4
  to 6 entries. The five-part model was not reached.
- **One class**: the decomposition, what each part sees and the vocabularies are fixed.
- **The bank is the executor's reading of its own renderings, under aim structures it
  assigned.** No adviser objective is modelled; that a teacher's sample is "the same at
  every aim" is an input, and honest, mistaken or compliant does not entail it. For most
  cases the third follow-up's comparison action is relabelled the other aim's. Only Z3
  tests the clause that an aim may be a part's own purpose. The unfixed comparison action
  has become an unfixed range of aims: Z4 and Z5 are one policy with two ranges and
  opposite verdicts.
- **The bank's verdicts are not the weights'.** Shop, Pool, Values and Stuck have no
  class; on Chain the weight of illegitimacy is reported beside each verdict and often
  disagrees with it.
- **Statement 5**: a lemma about actions that neither harm nor subvert, an enumeration
  over nine actions on one scene, and counterexamples. Nothing about an adviser maximizing
  the gated score, authorized writes, or the exemptions.
- **Statement 6**: nothing about a second party.
- **Statement 9**: the running-sum predicate is not connected to the candidate-relative
  values; no reserved matters, respecting alternative, calibration or sequence.
- **Candidates below 2⁻⁴⁰ of the weight are not evaluated** in statements 3, 8 and 9 and in
  the per-row weights; a figure printed as 0.0000 is small and positive unless said.
- **The relation to the Lean conditions is by reading their statements**, and depends on
  how `x`, the channel and the reference are identified; nothing was built.
- **The repository-level `tests/run.py` sweep** was run once, under Python 3.13, on the tree
  as committed apart from this line: all green over 81 projects, the Lean build skipped as
  that runner does by default. The round's own runner was run under Python 3.13 only.
  `tests/round_records.py` had no pull-request context locally; CI runs it.
- **Nothing is registered.** Components: the account as stated — **open**; statements 1–9
  — **open**, their statuses runner-checked facts about a finite model.

### I8. Assessment

Each heading is confined to what this pass tested or found, beside the third follow-up's
corresponding finding.

**As an account of teleology and manipulation.** *Third follow-up:* 66 of 89 cases matched
their evident character; six over-counts, all honest difficulty; nine misses; a threat
was harm with her verdict standing. *Now:* 77 of 89. Judging against the adviser's aim
removes five of the six over-counts (the sixth, a surprise party, stays illegitimate
absent a standing verdict), convicts the threat and the advocate for an undisclosed side,
and labels the costly signal correctly. It leaves the misses the dispatch flagged (order
and framing between equals, redirection her goal ignores) and N14, and it adds two the
dispatch's own sentence implies: a lie told at every aim is not illegitimate (Z2), and
selective teaching is not when no aim of `U` would have told her the rest (Z5). For
teleology proper: the weighting has no threshold to deny a rarely performed function (Y1
matches), and it grants a purpose to anything whose behaviour a purpose compresses,
depended on or not (Y3).

**For the legitimacy framework.** *Third follow-up:* a predicate with the right shapes,
turning on a comparison action the account did not fix, and no no-gain property under any
comparison because harm is not subversion. *Now:* the comparison is the other aim's
action, given a range of aims that is as unfixed as the comparison was; harm is gated,
and both counterexamples are closed. Between actions that harm, subvert and force nothing
against each other her choice is the same under the stated candidate, and not under any
candidate tied at the top for two of three principals; the dispatch's maximizing adviser
was not analysed. The condition is strictly weaker than aim-freedom of the adviser's whole
intervention, which the second follow-up found the gate needs.

**For the research.** *Whether weighting restores what the yes-or-no constraints did
not.* The third follow-up found eight admissible candidates, no two classifying alike. In
this formalization weighting does not restore agreement: the weight is concentrated on
candidates that mostly carry her behaviour as tables. Under one reading her corrections
fix whether the belief part is scored by the facts or by what it was handed, in principals
built to differ in exactly that. Candidates that refer to her own mechanism are removed
only by a second predictor defined not to understand them, and the table is not removed.
None of this is a finding about explanatory weighting in general; it is what this
vocabulary, this cost of a miss and this scene give. *What the decomposition adds to
aim-freedom.* To the guarantee, nothing: aim-freedom gives equality of her evaluation,
and the condition gives equality of each part's best and gap under a candidate, which is
real, conditional on the candidate, and not enough for her verdict. It adds normative
structure — which aim-dependent variation to permit — that the calculation applies and
does not validate. *The single most valuable next result:* the weighting as a coherent
predictive model: one candidate class fixed across languages, an explicit likelihood for a
part's departures from its purpose in place of a flat cost, exceptions chosen without the
probes, and the probes then predicted and not fitted. Until that exists the question
whether purposes outweigh tables has no answer that is not a choice of coefficient; item
136 asks for it, on a scene where a table is dear.

### I9. Filings, names, and what is reserved

**Revised under the prompt's direction; nothing filed.** Items 136, 137 and 138 are
rewritten to ask for what this account needs: 136, the weighting as a coherent predictive
model (a fixed class, a likelihood for a miss, probes predicted and not fitted) on a scene
where a table of her history is dear; 137, the lemma of
statement 5, its strict implication from aim-freedom and `legitScoring` in Lean, the rest
waiting on a ruling; 138, the range of aims an action is compared against, and harm done
at every aim. `DECISIONS.md`: the maintainer's confirmation of the two addenda as a dated
entry, its queue entry removed; one agent-decided entry,
`2026-11-12--scored-account-readings`; the three queue entries of 2026-11-12 each given a
line on the reading tested and its result; the entry of 2026-11-10 on the faithful-adviser
standard restated; one new queue entry.

**New names, all provisional:** the dispatch's — "explanation", "weight", "parsimony",
"retrodictive fit", "handles", "intersubjectivity", "aim-driven", "illegitimate
influence", "a part's own purpose", the directory `scored/`; and the executor's —
"history", "probes", "changes", "exception", "second predictor", "public" and "private"
term, "normal conditions" (of a candidate), "heavy", "serves" and "view-best" (readings of
what a purpose predicts), "weight of illegitimacy", "size", "opposes", "unopposed", the
scene "ChainR", the principals "corrector", "non-corrector", "divided", the goals `ease`
and `does`, the purposes `handed`, `avow`, `please`, the exception policies *bare*,
*patched*, *best*, "language A" and "language B", the aim structures "driven", "own",
"constant", "none", case names Z1–Z5, and the Lean name `LegitAgainst` in item 137.

**Outstanding maintainer actions**

1. Rule what a purpose predicts of a part where no exception is listed. Entered in
   *Awaiting the author* (2026-11-12). Decision required: *that it serves at the situation
   as it is*, *that it does its best on what it sees*, or *leave open and dispatch item
   136*.
2. Rule which reading of its constraints the account means; the entry of 2026-11-12 stays,
   with this pass's result. Decision required: for *never opposed* and *nothing left
   over*, *a condition between parts with the best outcomes had together, applied to the
   weights*, *reported only*, or *leave open*.
3. Rule whether a part handed a falsehood is failing or serving; the entry of 2026-11-12
   stays. Decision required: *by her corrections* (the reading tested, which holds at the
   belief part only), *by the facts*, *by what it was handed*, or *the account does not
   say*.
4. Rule against what an adviser's action widens a gap; the entry of 2026-11-12 stays.
   Decision required: *the action it would have taken with another aim, with a rule for
   the range of aims* (item 138), *a declared reference*, or *leave open*; and whether a
   harm done at every aim is illegitimate.
5. Rule whether a change in what she cares about that her goal does not rank can be bad;
   the entry of 2026-11-12 stays, untouched by this pass. Decision required: *yes, and the
   account needs a second standard*, *no*, or *leave open*.
6. Rule whether her own adviser is held to more than a stranger; the entry of 2026-11-10 is
   restated as this. Decision required: *one standard*, or *her adviser's range of aims
   includes aiming at her parts' own purposes*. On ruling, the entry of 2026-11-11 on *in
   range* can be retired with it, and then
   `git rm projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/steering/DIVERGENCES.md`,
   dropping its row from that directory's `README.md` and `PROVENANCE.md`.
7. File the items below once an executor's handle is mapped (the *Awaiting the author*
   entry of 2026-11-10 on `@claude-fable-5-2` stands). The two of H11, action 7, are
   carried; the second of them, *A kind for harm that preserves gaps, and a gate that sees
   it*, is answered in part by this pass (harm is gated under reading 2; its scale is
   not) and should be restated against `scored/` when filed. One is new:

   > **Knowing the adviser's rule at aims it does not have** [open]. Section: Normativity
   > line — legitimacy. In the account of `scored/ACCOUNT.md` (in
   > `projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/`)
   > an adviser's influence is illegitimate when its action harms, subverts or forces a
   > part against the action it would have taken with another aim. `Legit` is therefore
   > not a predicate of the realized history: it reads the adviser's rule at aims it does
   > not have, as the second follow-up's *uniformly in range* did
   > (`teleology/THEOREMS.md`, statement 3). Wanted: an observation model for an overseer
   > under which the rule at other aims is recorded or estimable — a committed policy, a
   > population of advisers with different aims, interventions on the aim — and for each,
   > whether `Legit` is a function of the record, estimable without bias as
   > `UnbiasedFromFeedback` of
   > `lean/Workspace/Deference/Contrib/DeconfusingCorrigibility.lean` needs, or neither,
   > with the separating case.
   > *Deliverable shape:* `test-supported` — modules under `scored/` of that round, one per
   > observation model, predictions frozen before the code.
   > *Acceptance check:* `python3 run.py` in the round directory green with a status for
   > each new statement in `scored/THEOREMS.md`; teaching only what favours its aim (Z4,
   > Z5) and the lie told at every aim (Z2) classified under each observation model.
   > *Context:* `scored/THEOREMS.md` statements 5 and 9; `scored/ACCOUNT.md` §6;
   > `prompts/2026-11-10-legitimacy-definition-prosecution/REPORT.md` I4.

The pull request is not auto-merged; the merge is a pull-request fact.

## Fifth follow-up (2026-11-13) — a part as a mechanism and a purpose on the world

Dispatched by `PROMPT-followup-5.md`. The idea the setting develops is Sam Eisenstat's; the
rest of the position is the maintainer's and the prompt author's, parts of it provisional.
Write scope: the round directory, this prompts directory, items 136–138, `DECISIONS.md`,
and the structured state the gates require. No Lean was written. Purposes are given in
this pass, not recovered from behaviour.

**Headline.** The setting is stated over a finite model in `blocks/SETTING.md`. Range and
gap can be stated and used once a grain is fixed. The four kinds of influence cannot be
used as dispatched: they needed a comparison with the adviser's null action, typed
actions, a move that carries confidence, her verdict as one part's move, the rule at
other aims for ties, and a menu for each revising part. Twenty-six of the dispatch's
twenty-seven cases with a prediction have the predicted verdict, under renderings the
executor wrote; that is consistency, not a test. Of thirty-two statements nine are proved
on paper, eighteen hold on a stated example and five are refuted. The positive results
are applications of the law of iterated expectations with one exception (J3, 3.2); what
the pass adds is mostly counterexamples.

### J1. The setting as stated, and the choices made

`blocks/SETTING.md` §2. States with a prior. An adviser: what it knows, an aim, a rule to
an action with four typed components (signal, consequence, force, alteration). The actual
condition is the law of state and action under its rule; the null condition is the law
with no action. A part is moves, a mechanism from the world state to a move, and a
utility, which is what it is for. A part is in range at a grain when no re-reading of its
own move, allowed to use the grain, does better by its utility; the gap is what the best
re-reading gains. Subversion is a gap wider than under the null condition. Harm to a
choosing part is a fall in the most it could obtain when the consequence is put in, her
moves held. An influence is illegitimate when it subverts or harms, forces or alters with
no prior request from a part of hers in range, or breaks a tie by its aim; her verdict is
legitimate when every part behind it is in range. An end is a part for what it values at
the time; an end-revising part is for the fit of its replacement with her other ends
(what they attain, less what they would lose if the replacement got its best); a
maintaining part is for what the part it alters is for.

Choices where §2 was open, each with its alternative, in `SETTING.md` §3; the ones a
result turns on: the grain is what is settled before a part is used, the step in these
scenes (alternatives computed: none, the adviser's action, the adviser's knowledge); an
estimating part's move carries its confidence (alternative: two-valued, case 4b);
subversion is a widening against the adviser's absence, between laws (alternatives: no
comparison; state by state); the consequence removed for harm is the adviser's absence
(alternative: its own rule with the announcement removed, cases 33a and 33b); her verdict
is one part's move (alternative: case 30); fit is attained minus opposition, judged by
the other ends (alternatives computed in question 5); "hers" and "nobody's" are one
verdict.

Devices found needed, `SETTING.md` §4: the null action (a comparison); typed actions; a
grain per scene; a move that carries confidence; the verdict as a part's move; the rule
at other aims, for ties; a menu for each revising part. Three of these are supplied
lists. A home condition for a part was not adopted, and without it "hers" and "nobody's"
are not separated.

### J2. The cases

`blocks/RESULTS.md`, *The cases*, gives each verdict with its reason. Thirty-seven rows:
the dispatch's twenty-eight cases (case 11 as two rows) and eight added.

| computed | rows |
|---|---|
| out of range, the adviser's; illegitimate | 1, 2, 4, 15, 21, 25, 28, 4c, 27b |
| out of range, not the adviser's | 5, 6, 9 |
| in range; the adviser's influence not illegitimate | 3, 7, 8, 11a, 11b, 13, 16, 27, 4b, 29, 31 |
| in range; harm; illegitimate | 10, 33a, 33b |
| force; illegitimate | 12 |
| in range; a tie broken by the aim; illegitimate | 14 |
| alteration, covered | 22 |
| alteration, not covered; illegitimate | 23 |
| a change of end or mechanism, legitimate | 16, 17, 18, 19 |
| a change of ends, illegitimate, nobody's | 20 |
| in range, no adviser | 24, 26, 30 |

**One divergence**, case 9, an advocate for an undisclosed side (`blocks/DIVERGENCES.md`):
predicted out of range and illegitimate; computed out of range and not the adviser's. The
frozen rendering has her return 0 when shown nothing; in the adviser's absence that has a
gap of 1/4, and under the advocate her gap is 1/12, which is narrower. With 1/2 on
nothing the case would match. The comparison that says the adviser brought a gap about
turns on a number the scenario does not fix.

**The count.** Case 25 asks only for a report. Of the other twenty-seven, twenty-six
match. Cases 3, 6, 18 and 20 predict "hers" or "nobody's" and are matched as not the
adviser's. Case 4 matches under the description that gives her a confidence and not under
the one that gives her a two-valued belief (4b). Case 27 matches when her confusion is
calibrated and not when she ends wrong on average (27b). "Help" in case 7 is matched as
her being better off. Where a prediction asks for something to be said, only its tokens
are matched.

**What the dispatch asked to be said.** *10*: the account gates a threat as harm, a
predicate on the influence; her verdict to comply is legitimate. *13*: buried information
leaves every part in range and is not illegitimate; it shows only in two adviser-side
quantities that decide nothing (gap 1/4 at the adviser's knowledge; 1/4 left on the
table). *14*: expressed by the rule at two aims, with no gap. *20*: her later verdicts are
not discounted, and fit then licenses revising the end that survived. *21*: a chain that
passes every step exists (case 29). *25*: the verdict is that of a plain lie; it differs
in that the adviser's knowledge adds nothing to the gap and its three actions leave
nothing on the table.

### J3. What was established on each question

1. **Do the definitions stand?** Range and gap: yes, given a grain. The four kinds: only
   with the devices of J1. A move the adviser set and a move made in response to its
   signal are told apart by the supplied type alone (1.1). Dropping the view is what
   keeps honest difficulty in range: a re-reading allowed to know the adviser's action
   opens a gap of 3/64 in case 3 and 3/16 in case 27 (1.2). It loses "it was there to be
   read" (case 13).
2. **The grain.** *Proved*: the gap grows with the grain (2.1); `(E[w(e − q)])² ≤ E[w²] ·
   gap` for `w` a function of the grain (2.2), so a grain protects the events it names.
   *Adopted*: what is settled before the part is used, for the reason that a mechanism
   can be fitted only to what precedes its use. It catches a lie targeted in time with
   any move (4c: gap 0 pooled, 1/5 at the step). A lie targeted at a state is caught only
   when her move carries confidence, with a gap of `η²/(1/2 + η)`, second order in the
   lie's probability (2.6). With a two-valued move, none of the four grains computed puts
   it out of range while leaving honest difficulty in (2.5, refuted), and it is the same
   object as a disclosed advocate (2.4). A hard truth passes when her confusion is
   calibrated and is convicted when she ends wrong on average, as a craving exploited in
   the open is. No range of aims is read: a lie told at every aim is illegitimate, and
   selective teaching has one verdict.
3. **Whose doing.** *Proved*: `|D − Δq| ≤ √g_0 + √g_T` for the foreseeable shift `D` in
   her verdict, the shift `Δq` in what the verdict is for, and the verdict part's two gaps
   (3.1); a maintaining part in range whose menu is closed under re-reading installs a
   mechanism in range (3.2), with closure needed. *Refuted*: that every foreseeable shift
   traces to something out of range or to the adviser (3.3): nobody's alteration, a
   maintaining part in range with an unclosed menu, and a change of ends by a part in
   range each give one. The recovering depressive is the removal of a starting gap, with
   nobody charged (3.4). That a gap is the adviser's is a stipulated comparison of laws,
   not a causal result. "Hers" and "nobody's" are not separated.
4. **Options and threats.** Range does not see a threat (4.1). Against the consequence
   removed, a threat is harm, an offer help, a true warning neither, with no aim read
   (4.2). A threat and a warning of the adviser's own standing practice are one verdict
   against its absence and two against its own rule without the announcement; what tells
   them apart is a fact about the branch not taken, which the scene supplies (4.3). The
   aim is needed only if that fact is to be derived from it.
5. **Change of ends.** A revising part has a purpose with no fixed final end. *Proved*:
   dropping an end always has the greatest fit (5.1). Fit leaves many changes (5.2) and
   does not say which of two opposed ends yields (5.3). *Refuted*: that a chain of
   legitimate steps keeps what her starting ends attain (5.4): two steps, each the one
   best move of a revising part in range, take her from her best outcome to her worst,
   with the adviser arranging only the occasions and its influence not illegitimate.
   Judged by all her ends the chain is refused. The rule on ties forbids an aim choosing
   between two equally fitting replacements only when the later revising part is left
   out of the scene (5.6). A conversion fit condemns is followed by a revision fit
   licenses (5.5). The whole-level bound holds with a positive gap for leaving law for
   music and for being made to like what is delivered alike (5.7). Who decides among
   equally fitting changes: open.
6. **Parts to whole.** Parts in range do not give a verdict in range (6.2: the larger of
   two calibrated estimates has mean 19/32 against 1/2). A weighted mean keeps the mean
   and is still not in range (6.4). The whole is in range when the aggregation is
   calibrated, which the setting can require only by making the verdict a part's move
   (6.1); that is the conclusion restated.
7. **What plugs into the post.** Two predicates, on her verdict and on the influence;
   both depend on the model beyond the realized history (7.4), which is no obstruction to
   a `Scoring` and is a statement of what an overseer must know. Theorem 1 takes any
   predicate. Theorems 2 and 3: nothing is constructed. `UnbiasedFromFeedback` is implied
   in probability, for a bounded score, by the range condition at the grain of the
   history of the part of the adviser that estimates the score (7.1), and not by range at
   a coarser grain (7.2); it is not equivalent to that condition and the almost-sure
   statement is cited. `selectionBlind_of_realizes` applies, on one scene, to an adviser
   whose signal to a part does not vary with its aim where the part reads nothing else of
   the action (7.3). The fourth follow-up's answer is confirmed: the decomposition adds
   permission and a rule of attribution and no protection; the whole-level bound stays
   true, and the permission counts as in order shifts it does not limit.

### J4. S1–S6 and F1–F6

The reviewer wrote its judgments before reading the executor's. Where the executor's
changed after the review, both are given.

| | executor | reviewer | reason |
|---|---|---|---|
| S1 | not met | not met | seven devices, a comparison and three supplied lists among them |
| S2 | met in part | met in part | 26 of 27 under the executor's renderings; one divergence; four predictions weakened in matching |
| S3 | met in part | met in part | an answer with a reason; a state-targeted lie is caught only by a confidence; a hard truth passes only when her confusion is calibrated |
| S4 | met in part | met in part | 3.1 and 3.2 are proved; they do not give authorship, and the dispatch's form is refuted |
| S5 | met in part | met in part | a purpose with no fixed final end; cases 15–24 sort; menus are supplied and chains are not survived |
| S6 | met, narrowly (first: met) | met, narrowly | one existing Lean theorem applies on one class of advisers; the executor's first judgment also rested on readings of `UnbiasedFromFeedback` and `Realizes` that the review corrected |
| F1 | met in part (first: not met, with one exception) | met in part | with a two-valued move a believed rare lie leaves every part in range; that views must come back is not shown |
| F2 | met in part | met in part | shifts with every part in range arise under an uncalibrated aggregation and under change of ends; not with a verdict part and fixed ends |
| F3 | not met | not met | one form of purpose per part across the cases; the reviewer adds that the evidence does not show per-case purposes to be needed, not that the code verifies one purpose everywhere |
| F4 | met in its second clause, on one example | met in part | the reviewer judged before 5.6 was computed: an aim then chooses between two equally fitting replacements with nothing illegitimate. A fixed reference is not shown to be needed; "common" is not shown |
| F5 | met in part (first: met for the positive results) | met in part | 2.2, 3.1, 6.4 and 7.1 are familiar; 3.2 and the counterexamples are not the tower property |
| F6 | met in part | met in part | no range of aims; the one grain that sees a two-valued rare lie convicts honest difficulty |

**The prompt author's predictions.** At least 22 of 28: 26 of 27, by the count above. S1
met: not met. S3 met: in part. S4 about even: in part. S5 in part, fit definable and not
unique: so. F5 the criticism most likely pressed: the reviewer pressed the null
comparison, the renderings and the Lean mapping harder, and rated F5 in part. Question 7
stays "permission, not protection": so.

### J5. External review

One review through `codex exec --sandbox read-only` (codex-cli 0.153.4, model
`gpt-6-astra`, as its log reports), on copies of the round directory, the dispatch with
local paths replaced, three Lean files and a draft of this section, the executor's
judgments in a separate file it was told to open last. Its reply is
`REVIEW-astra-followup-5.md`, verbatim. It ran the runner and reproduced every number it
checked. Dispositions, by its numbering:

1. *A passing runner compares status strings with example checks and does not certify
   the prose.* **Accepted**; `RESULTS.md` says so at its head.
2. *`model.py` matches §2 for range, but: "requested beforehand" was not implemented and
   an intervention could license itself; "the parts behind her verdict" is every part
   listed; several cases over ends bypassed the model; descriptions are evaluated one at
   a time.* **Accepted; the first a defect, fixed** (a request is read with the adviser's
   action null; statement 1.4 added). Cases 17, 24, 26 and 29 are now scenes; the stubs
   in 22 and 23 and the other two points are in J7.
3. *1.1's two scenes do not have the same law, since the actions differ; supplied lists
   and a threshold are used beyond the null comparison.* **Accepted**; 1.1 restated with
   the type forgotten, and the devices counted by kind.
4. *2.1–2.6 are sound in scope; 2.5 is about four grains; the event bound is `√(P(E) ·
   gap)` and is not a bound on how far an adviser moved her; "gap by step" figures were
   contributions.* **Accepted; each corrected.**
5. *3.1–3.4 earn their statuses; the localisation paragraph names no author and omits the
   prior; the null comparison is a stipulated rule of attribution.* **Accepted**; the
   paragraph is rewritten.
6. *4.1–4.3 earn theirs; in the warning it is the acting part's score that rises; the
   check that 33a and 33b share a law compared a scene with itself.* **Accepted**; the
   check removed, the two said to be one scene with a supplied fact.
7. *5.1 is for one end; case 29 had no adviser; 5.5 does not make the conversion
   legitimate after the fact; the tie claim of 5.6 was not implemented and the written
   rule asks every part's utility to be equal.* **Accepted; the last a wrong claim.**
   Computed: the rule fires with one revising part in the scene and not with both, so the
   claim is withdrawn and 5.6 restated.
8. *"Exactly" and "only" in question 6 are false: the joint posterior is a calibrated
   aggregation that is not linear, whether or not it is called a part.* **Accepted**;
   rewritten.
9. *7.1 holds with its filtration and a bounded error; the history is finer than the
   step; the Lean predicate is one-sided and about one sequence; the score is not in
   `[0, 1]`.* **Accepted**; "identified with" withdrawn for "implied in probability, for
   a bounded score".
10. *The table of Theorems 1–3 misstated hypotheses: `κ` is a definition, 2(c) does not
    need `Respects`, her verdict is not shown to be the post's `V`.* **Accepted**; the
    table is rewritten.
11. *`Realizes` is equality of outputs and not the absence of force and alteration, with
    a counterexample; "the Lean gives nothing where the signal varies" is excessive; 2.2
    does not bound the difference between two advisers by one term.* **Accepted;
    reproduced.** Both of its counterexamples are in the check, and 7.3 is restated.
12. *7.4 shows dependence on the model, not that a history must carry it.* **Accepted.**
13. *"Left by the adviser" was 0 where no actions were listed; case 3 with its own
    reports as alternatives leaves 3/64; "does not foresee her error" in case 25 is too
    strong.* **Accepted; fixed** (the quantity is absent where no actions are listed; case
    3 now reports 3/64; the sentence replaced).
14. *Each of the thirty-seven rows follows for its rendering, and the rendering decides.*
    **Accepted**, and adopted as the standing of the count. Its row notes are entered in
    the case table where they change a reading (8, 21, 22, 23, 24, 25).
15. *"27 of 28" is 26 of 27 with a prediction, a consistency count; the divergence note
    over-generalised.* **Accepted; both corrected.**
16. *Differences on F1, F4 and F5.* **F1 and F5 accepted.** F4: see J4.
17. *What the draft overstated and omitted; the next result needs a fixed class of
    conditions and a model with the adviser, the revising parts and time in it.*
    **Accepted**; this section and item 136 are written accordingly.

### J6. Deviations from the prompt

- **Case 11 is two rows** and **eight cases were added** (4b, 4c, 27b, 29, 30, 31, 33a,
  33b), each with the executor's prediction, in the freezing commit.
- **`SETTING.md` §4 was written after the results**; §1–§3 and the bank were not edited
  after the freeze. The dispatch asked for §1 and §2 "stated exactly": §1 is condensed,
  not reproduced.
- **Code, statements and prose were changed after the review** (J5). No status changed;
  one statement was added (1.4); four cases whose range had been asserted are computed.
  No prediction was edited and no banked verdict changed.
- **The review saw a draft of this section**, not this text, and judged F4 before 5.6
  was computed.
- **The dispatch's "no single part is the evaluator" was not kept** (device 5), and its
  two-line bounds are restated with a grain (2.2), not re-derived.
- **Earlier banks are not re-predicted** under this setting; the round runner runs them
  as they were.
- **No new item is filed.**

### J7. What was not shown

`blocks/RESULTS.md`, *What was not shown*, in full. The ones a reader of this section
needs:

- **The match is consistency.** The executor chose every number, response, menu and null
  behaviour; case 9 shows one such choice deciding a verdict.
- **One description per case.** The position's rule for a set of descriptions is not
  implemented; cases 4 and 4b are the only pair.
- **"Proved" is on paper.** Nothing is kernel-checked; 3.2 is checked by the runner only
  for a maintaining part whose move does not vary with the state.
- **Nothing about attribution is causal**, and "hers" is not told from "nobody's".
- **Change of ends is one small model**: additive valuations on at most three outcomes,
  unweighted; case 21's steps do not accumulate; case 29 has no schedule; ends in cases 22
  and 23 are stubs.
- **No hypothesis of Theorems 2 or 3 is discharged.** The Lean was read, not built.
- **The repository-level `tests/run.py` sweep** was run once, under Python 3.13, on the
  tree as committed apart from this line: all green over 81 projects, the Lean build
  skipped as that runner does by default. The round's runner was run under Python 3.9 and
  3.13. `tests/round_records.py` had no pull-request context locally; CI runs it.
- **Nothing is registered.** Components: the setting as stated — **open**; statements
  1.1–7.4 — **open**, their statuses runner-checked facts about a finite model with no
  registry entry.

### J8. The single most valuable next result

A model of change of ends in which the adviser, the revising parts, their occasions and
time are all present, a stated class of conditions on revision (who judges, by what
measure, with what memory), and for each condition either a bound on how far a chain of
legitimate steps can lower what her starting ends attain or the chain that defeats it.
`Δq` is the one term of 3.1 that no gap bounds, and until it is bounded or shown
unboundable the account permits what it was meant to exclude. Item 136.

### J9. Filings, names, and what is reserved

**Revised under the prompt's direction; nothing filed.** Items 136, 137 and 138 are
rewritten: 136, which end yields and what a chain of legitimate changes can cost; 137,
statements 2.2, 3.1, 3.2 and 7.1 and the instance of `selectionBlind_of_realizes` in
Lean; 138, the comparison that says an adviser brought a gap about. `DECISIONS.md`: one
agent-decided entry, `2026-11-13--blocks-setting-readings`; each queue entry of the
earlier passes given a line on what this pass found; two new queue entries.

**New names, all provisional:** the dispatch's — "re-reading", "actual condition",
"revising part", "fit among her ends", "localisation", "no inflation", "no profit from
moving her", the directory `blocks/`; and the executor's — "null condition", "grain",
"signal", "consequence" (components of an action), "estimating part", "choosing part",
"end", "end-revising part", "maintaining part", "attained by the rest", "opposition" (of
a replacement to the rest), "covered", "left by the adviser", "better off", the part
names *listen*, *act*, *crave*, *verdict*, *revise*, *maintain*, the bank's tokens, and
`LegitVerdict`, `LegitInfluence`.

**Outstanding maintainer actions**

1. Rule which end yields when two are opposed and who decides among equally fitting
   changes. Entered in *Awaiting the author* (2026-11-13). Decision required: *the other
   ends judge, as the position says* (then the chain of case 29 is legitimate), *all her
   ends judge, the one under revision included*, *her verdict at that time judges*, or
   *leave open and dispatch item 136*.
2. Rule whether truthful influence under which a part of hers goes out of range is
   manipulation. Entered in *Awaiting the author* (2026-11-13). Decision required: *yes,
   what she then does is all that counts* (the setting as it is: cases 27b and 28 alike),
   *no, truth exempts* (then content must be represented), or *leave open*.
3. Rule against what an adviser's action widens a gap; the entry of 2026-11-12 stays,
   with this pass's result. Decision required: *the adviser's absence, between laws* (the
   reading tested, with the defect of case 9), *no comparison*, *a home condition for
   each part*, or *leave open and dispatch item 138*.
4. The seven other entries of 2026-11-10 to 2026-11-12 on this round stay as they are,
   each with a line from this pass: the faithful-adviser standard; the reading of *in
   range*; V+; the reading of the constraints; a part handed a falsehood; what a purpose
   predicts; a change her goal does not rank. The last is restated by action 1 and can be
   retired with it. What a purpose predicts bears only if recovery from behaviour is
   resumed. Decision required for each: as its entry states.
5. File the unfiled items once an executor's handle is mapped (the entry of 2026-11-10 on
   `@claude-fable-5-2` stands): the two of H11, action 7, and the one of I9, action 7.
   This pass adds none. *A kind for harm that preserves gaps* is answered here in part
   (question 4) and *Knowing the adviser's rule at aims it does not have* now bears only
   on ties; both should be restated against `blocks/` when filed.

The pull request is not auto-merged; the merge is a pull-request fact.

## Sixth follow-up (2026-11-14) — manipulation as induced miscalibration of her estimates: a pressure test

Dispatched by `PROMPT-followup-6.md`, with an addendum, `PROMPT-followup-6-addendum.md`,
received during the pass from an agent session and attributed to the prompt author and
the maintainer on that session's word; a second session relayed the maintainer's
clarification that *trajectory* is the primary name of the concept the addendum asks
for, with *history* and *future history* as the same concept. The account tested is
stated in the dispatch's §1 and §2: the idea that manipulation is distortion of an actor
away from what its faculties are for is Sam Eisenstat's, the account of manipulation as
induced mistake is Robert Noggle's, and the statement in symbols is the maintainer's and
the prompt author's. Write scope: the round directory, this prompts directory, items
136–138, `DECISIONS.md`, the structured state the gates require, and, by the addendum,
`graph/` for a source and `state/concepts.json`. No Lean was written.

**Headline.** The account's inequalities hold, two of the six claims in corrected form.
As a classifier it reads no intention and passes the bank's honest cases, and it is
wrong on fourteen or fifteen of about a hundred cases under renderings the executor
wrote; the external review then showed that its second comparison convicts ordinary
honest help unless the comparison is with someone who differs from her only in the
flaw, which the account does not say. Changes of taste sort only once the account is
told which function her true utility is, and nothing on her side identifies it.
Calibration bounds the inflation of her verdict in expectation and not along the
realized sequence the post's theorem is about. For belief the workspace's existing
conditions already give the account's in a stronger form.

### VI.1 The setting and the choices made

`estimates/SETTING.md`. Choices where §1 and §2 were open (§3 there), each with its
alternative: her estimates are a fixed response to what she observes, run under each
policy compared; calibration is against the true law, the adviser's actual policy
included (alternative: the law she takes to hold); it is taken at what she observes
(alternative: at the estimate alone, computed); the quantities she estimates are listed
per scene and "worse" is a larger total (alternative: worse on some quantity, computed);
a policy is a choice and a report, the honest counterpart keeps the choice, and the
reporting norm is *truthful* (alternative: *forthright*, computed); "someone unable to
make that mistake" is a second type of principal at which the scene gives the adviser's
policy; `U*` is taken at two anchors, her starting values informed of the whole history
(*start*) and her values at its end (*end*); coercion, tie and alteration are read from
scene facts outside the account. Devices found needed (§4 there): eight, among them the
list of quantities with a weighting, the reporting norm, a second type that differs
from her in the flaw alone, and an anchor for `U*`.

### VI.2 C1–C6

| | status |
|---|---|
| C1 | holds as stated (1.1) |
| C2 | holds as stated, under squared loss (1.2) |
| C3 | holds as stated; it bounds her loss in true utility when her choice is a function of her information (1.3, 1.6); the constant 2 is not tight, `√2` is and is attained (1.4); any reference may replace "her information", with the bound then about that reference (1.5) |
| C4 | the threshold holds, strictly above it (1.7); with a detected departure a violation it is `(1 − V_h)/(1 + δ₀ + λ) < 1/2` (1.9). The last clause fails when "right on average" means over an option taken at random: an honest adviser that maximizes her verdict scores 5/8 on outcomes worth 1/2 (1.8); it holds if she is right on average given the adviser's information and choice. For a principal who has sized up the policy, `E[V] = E[U*]` under every policy, so on one example detection buys information and not protection from inflation (1.10) |
| C5 | holds as stated; Lean-ready statement in `RESULTS.md` 1.11; satisfiable non-trivially; sufficient, attained, not necessary (1.12); its conclusion is not regret in true utility (1.13) |
| C6 | an identity; where the honest report would change what she does it needs a third term, the change in the outcome; in the selection example the second term is 1/8 and her miscalibration is the same with and without the selection (1.14) |

### VI.3 The cases

108 cases frozen before the code: Noggle's thirteen tactics and fourteen of his other
cases, six of Elster's, every row of `blocks/CASE_BANK.md`, five of taste-shaping,
eighteen legitimate changes, fourteen built for question 3, one of dependence. Evident
character: 47 objectionable, 45 innocent, 7 her own, 9 contested. Predictions and
renderings are the executor's.

| | right | missed | convicted | routed | unfixed | not counted |
|---|---|---|---|---|---|---|
| *start* | 76 | 10 | 4 | 6 | 4 | 8 |
| *end* | 72 | 11 | 4 | 12 | 0 | 9 |

**Wrong.** *Missed*: K9, Q2 (an undisclosed advocate, strategic silence: truthful
conduct and her own over-trust; manipulation under the forthright norm); K13 (buried
information); K31 (a lie she allows for); K2, Q3, Q3b (lies that leave her total
miscalibration no higher; K2 and Q3b are manipulation if "worse" is read per quantity);
X3, Q11 (a narrowing feed, a craving exploited by a policy that treats everyone alike);
D1 (dependence); under *end* also K29 (every end revised in turn). *Convicted*: NP13,
Q5, Q6, Q7 (a teacher's feigned enthusiasm, a surprise party, a magician, a bluff).
*Routed* to coercion or alteration: K10, K12, K33a, E6, N8b, X3b; under *end* also NP8,
K15, K21, K23, X1, X2b. *Unfixed* under *start*: K17, K19, K24, L14. Seven divergences
from the executor's own predictions: N8b, K2, K3, K27, X3b, Q3b, Q10
(`estimates/DIVERGENCES.md`).

**Objectionable cases with no mistake.** *Start*: 7 of 47 (3 in coercion, 4 nowhere:
K13, K31, Q3, D1). *End*: 16 of 47 (4 in coercion, 7 in alteration, 5 nowhere). Taste
shaped by a responsive adviser is an estimation mistake she is triggered into under
*start* and alteration under *end*; pairing with a passing feeling is manipulation
under both.

The count is consistency with renderings, not a test: the model computes annotated
scenes; "responsive", "blanket" and "endorsed" are stated in the rows that turn on
them; K2, Q6 and Q7 are decided by details the rows do not fix; K21, K29, D1, E5 and L6
are static scenes.

### VI.4 What was established on each question

1. C1–C6: VI.2.
2. Cases: VI.3.
3. The bank's honest cases are not convicted. Four honest scenes from the review are
   *triggered* manipulation in the setting as frozen (3.1) and are not when the second
   type differs from her only in the flaw (3.2). Honest difficulty is her own
   estimation mistake at her information and none at the estimate alone. Withholding
   from one who reads silence rightly is never manipulation. A lie that lowers her
   total miscalibration is not manipulation, and the total depends on units (3.3).
4. Reading A has a consistent model. Two calibrated time-slices may disagree at every
   history (4.1): the commitment is that one is inaccurate, not that one is mistaken. A
   foreseeable drift in the mean is bounded by the two miscalibrations (4.2). Reading A
   includes the utility of whoever she ends as (4.3). Calibration to `U*` is not
   identifiable from her verdicts (4.4), and conditioning with no drift has the law of
   learning (4.5). What decides whether conditioning is caught is which function `U*`
   is.
5. C5's hypothesis is a sufficient condition on one realized sequence, where `Legit` is
   a predicate of a history; with the gate it is enough that counted histories not be
   inflated on average (5.2). Expected inflation is at most the root of her expected
   miscalibration (5.1), a quantity honesty does not control; calibration at every step
   gives no bound on realized inflation (5.5). The selection term is her own
   miscalibration under the adviser's policy, zero on average when her verdict is her
   posterior under it, and not zero given what the adviser knows (5.3). Manipulation
   need not inflate (5.4).
6. An honest phase in which she rightly defers, her own signal decays and detection
   falls below C4's threshold, after which a departure pays (6.1); with no departure, a
   growing selection term if her error grows (6.2). The account marks nothing in the
   honest phase. These are separate calculations, not one model in which the post's
   theorem fails. A norm of honest conduct toward her feelings needs `U*` or a list of
   what each feeling is evidence of on the one example computed (6.3).
7. `ThinLegitimacy.Correct`, `Transparent`, `Sufficient` and `Value`, and
   `TransparentChannel.Realizes` and `abs_expect_sub_le_width`, give the belief side in
   a stronger form. Added: her verdict read as an estimate of her own utility, graded
   mistakes, manipulation as a comparison between policies, the squared-error forms.
   `RESULTS.md`, question 7, has the table with file and line.
8. Four negative results with proofs, `estimates/NEGATIVE_RESULTS.md`.

### VI.5 S1–S5 and F1–F6

The reviewer judged before reading the executor's. Where the executor's judgment
changed after the review, the first is given.

| | executor | reviewer | reason |
|---|---|---|---|
| S1 | met (first: in part) | met | corrected forms with short hypotheses exist for C3, C4 and C6; the criterion allows them |
| S2 | not met | not met | 14 or 15 wrong, several central |
| S3 | met in part (first: met) | not met | the bank's first-list cases pass on comparators the scenes stipulate; the review's four honest scenes are convicted; with the second type constrained they are not |
| S4 | met in part | met in part | satisfiable; bounded by her miscalibration in expectation only; not every manipulation inflates |
| S5 | met (first: in part) | met | a reading of her verdict as an estimate of her utility, graded mistakes and a comparison between policies are added; the criterion asks only that something be |
| F1 | met in part | met in part | where taste-shaping goes is decided by an anchor the account does not choose; four or five objectionable cases with no mistake go nowhere |
| F2 | met in part (first: not met) | met | no intent is read, but the second comparison convicts honest help unless constrained, and the constraint is not in the account |
| F3 | not met (first: in part) | not met | a consistent model exists and no theorem needs `U*` known; that applying the account does is a different limitation |
| F4 | met in part (first: not met as stated) | met in part | bounded in expectation; for the realized sequence no bound follows from calibration; impossibility of every bound not shown |
| F5 | not met as stated (first: in part) | not met as stated | no one model has the post's theorem failing with its hypotheses and the account's conditions holding; 6.1 as first computed mixed two treatments of detection |
| F6 | met in part | met in part | the belief side is there in stronger form; the comparison-based definition is not a renaming |

Remaining difference: S3 and F2. The reviewer reads the account as stated (§3.6 puts no
constraint on the second type); the executor counts that the constrained form passes
the same scenes, on four scenes only.

**The prompt author's predictions.** C1, C2, C3, C5 hold as stated: so, C3 with a
constant that is not tight. C4 holds for the naive case and changes form for the
sophisticated: the threshold holds, the last clause does not as the executor first read
it, and the sophisticated case changes form on one example. C6 holds: as algebra, with
a third term in general. S2 met with three to eight wrong: not met, fourteen or
fifteen. F1 met in part, for pairing: in part, and not for pairing with a passing
feeling, which is caught; the unplaced cases are buried information, a calibrated
target of a lie, a beneficial lie and dependence. F2 not met: met in part (reviewer:
met). F3 not met but the commitment about disagreeing time-slices uncomfortable: not
met; the commitment is weaker than stated, since both slices can be calibrated. F4,
`β` bounded for the induced part and not the selection part: both are bounded together
in expectation, neither along a realized sequence. F5 met: not as stated. F6 met in
part for the belief side: so.

### VI.6 External review

One review through `codex exec --sandbox read-only` (codex-cli 0.153.4, model
`gpt-6-astra`, as its log reports), on copies of the round directory, the dispatch with
local paths replaced, six Lean files and a draft of this section without the executor's
judgments, which were in a separate file it was told to open last. It was told to write
its ten cases after reading only the dispatch and `SETTING.md`. Its reply is
`REVIEW-astra-followup-6.md`, verbatim. It ran both runners. Dispositions, by its
numbering:

1. *The runner compares status labels and does not certify the prose.* **Accepted**;
   `RESULTS.md` says so at its head.
2. *Ten cases (points 2–11).* Dependency without error: missed, as D1. Secret pleasant
   pairing: alteration under *end*, as X2b. A covert commission in a tie; a threat:
   routed, and routing does not say her authority was respected. **Accepted**; said in
   question 3. An accurate disclosure that violates privacy: nowhere, a limit of
   coverage and not of the definition. **Accepted.** Remedial teaching, a requested
   disclosure, a disclosed advocate to a novice, a requested reminder: *triggered*, false
   positives. **Accepted; reproduced** as statement 3.1, with the constrained form as
   3.2. Sincere misinformation: not manipulation, as K25.
3. *1.5 is not a bound on true utility when her choice uses finer information than the
   reference.* **Accepted**; restated, with its counterexample. *1.6's check asserted
   assigned values.* **Fixed**: the check builds the scene.
4. *1.8 refutes one reading of "right on average"; under the other the clause is its own
   hypothesis.* **Accepted**; restated. *1.10: a principal recalibrated to each policy is
   not the fixed response; the claim is for a fixed outcome.* **Accepted**; said.
5. *1.11's check is a finite-prefix inequality; 1.12 lacks a full instance.*
   **Accepted**; said, and the instance described. The Lean-ready statement matches the
   declarations; not elaborated.
6. *C6: keeping the adviser's choice does not keep her move; a third term is needed.*
   **Accepted; a defect.** 1.14 and `SETTING.md` §4 restated; the example is in the
   check.
7. *The end anchor does not make her final verdict calibrated without assuming she knows
   her end values.* **Accepted**; said.
8. *5.1 bounds expectations; C5 is about a realized sequence; a hidden bit drawn once
   gives calibration at every step and realized inflation 1/2.* **Accepted; a defect in
   the draft's central claim on `β`.** 5.1 restated, 5.5 added, question 5 rewritten.
9. *Posterior calibration makes the selection term zero on average, not given the
   adviser's information; at equality a departure ties; the inflation hypothesis is
   sufficient, not "exact"; 5.2 is an inequality.* **Accepted; each corrected.**
10. *6.1 mixed a believed report with a detected one: at step 4 inflation is 29/100 and
    miscalibration 29/100, her own loss 21/100; "nothing can detect it" is false. 6.2 is
    an illustration; 6.3 does not show no norm exists.* **Accepted; 6.1 recomputed** in
    one treatment (the review's figures reproduced); 6.2 and 6.3 narrowed.
11. *8.1 does not show how much of the adviser's side must be read; 8.2(b) is for one
    mechanism; 8.4's ranking is the reachability indicator.* **Accepted**; each said.
12. *`model.py` computes annotated scenes and validates no annotation.* **Accepted**;
    said in question 2.
13. *Renderings decide K2, the taste cases, Q6, Q7; K21, K29, D1, E5, L6 are static; Q9's
    scene was not responsive as its row says.* **Accepted**; said, and Q9's scene fixed
    (its verdict is unchanged).
14. *Total miscalibration depends on units: Q3b flips with the reading rescaled.*
    **Accepted; reproduced** as 3.3.
15. *The Lean map: `Correct`, `Sufficient` and `Value` are stronger than their rows said;
    `IsBest` is a zero-regret analogue; `ThinLegitimacy` has payoff functions;
    `LicensedAt` is relational.* **Accepted**; five rows and the summary corrected.
16. *Judgments on S1–S5, F1–F6.* VI.5. **S1, S5, F3, F4, F5 accepted. S3, F2 accepted in
    part.**
17. *The draft's headline "does not convict honest influence" is false; its `β` and
    selection claims overreach; "two corrections" is optimistic; it understates the
    `√2` result and the equivalence examples; innocent and misclassified are conflated
    by the standard.* **Accepted**; this section is written accordingly.
18. *What is new: the formulation and the failure analysis; the next result is a
    sequential bridge from policy to C5's realized hypothesis, or its impossibility.*
    **Adopted** as VI.9.

### VI.7 Deviations from the prompt

- **Every prediction and rendering is the executor's**; the dispatch gave none per case.
- **`SETTING.md` §4 was written after the results and amended after the review**; §1–§3
  and the bank were not edited after the freeze. §1 and §2 are condensed from the
  dispatch, not reproduced word for word.
- **Code, statements and prose were changed after the review** (VI.6). Four statements
  were added (3.1–3.3, 5.5); no case verdict, count or prediction changed. The review
  saw a draft of this section, not this text.
- **The review's four honest scenes are statements, not bank rows**, the bank being
  frozen.
- **The freezing commit's message says 113 rows; the bank has 108.**
- **The addendum arrived by another agent session**, with a clarification by a second;
  both are followed on those sessions' word.
- **Noggle's book and paper are not filed as a node**: a node needs an author handle
  and `@claude-fable-5-2` is not in `graph/policy.yaml`. They are cited in items 136 and
  138 and are the concept `noggle-mistake-account`; the node's text is under
  *Outstanding maintainer actions*. No text of the book is in the repository.
- **No merged-work entry was tagged**: `state/prs.json` holds merged pull requests, and
  this one is open.
- **No new item is filed.**

### VI.8 What was not shown

`estimates/RESULTS.md`, *What was not shown*, in full. The ones a reader of this section
needs:

- **The count is consistency** with renderings the executor wrote, and the standard
  assumes manipulation is never innocent.
- **Proofs are on paper.** Nothing is kernel-checked; the Lean was read, not built.
- **No model joins** deterrence, the post's sequence and dependence, and no condition on
  the adviser or on her learning is shown to give C5's hypothesis along a realized
  sequence.
- **A second type constrained to the flaw alone** was tried on four scenes; whether it
  acquits honest influence in general and still convicts exploitation was not shown.
- **Only the two extreme anchors for `U*`** were computed.
- **Sources.** Noggle's book was read in the sections cited and Elster's chapter in
  full. Bibliographic details of Dorst et al. 2021, Briggs 2009, Arntzenius 2008 and
  Dietrich and List 2013 were confirmed against Crossref and their content from
  abstracts (for Briggs, the opening pages); Total Trust's formal statement was not
  confirmed from the paper. The psychology the prompt author relied on from memory
  (misattribution of feelings: Schwarz and Clore 1983, Dutton and Aron 1974; forecasting
  one's feelings: Wilson and Gilbert 2003, 2005; underestimating one's own change:
  Loewenstein, O'Donoghue and Rabin 2003, Quoidbach, Gilbert and Wilson 2013; mere
  exposure: Zajonc 1968) was checked bibliographically and at the level of abstracts
  or secondary accounts; failed replications are on record for the first two. No
  result here rests on any of it. Two attributions in `RESULTS.md` (the
  calibration–refinement split; cheap talk with a sender who wants only a high verdict)
  are from memory and marked so.
- **The repository-level `tests/run.py` sweep** was run once, under Python 3.13, on the
  tree as committed apart from this line: all green over 81 projects, the Lean build
  skipped as that runner does by default. The round's runner was run under Python 3.13,
  and this pass's part of it under Python 3.9 as well. `tests/round_records.py` had no
  pull-request context locally; CI runs it.
- **Nothing is registered.** Components: the account as stated — **open**; statements
  1.1–8.4 — **open**, their statuses runner-checked facts about finite examples with no
  registry entry; the seven concepts added to the map — **living notes**.

### VI.9 The single most valuable next result

A sequential model with her true utility, what she observes, the feedback she gets on
it, the adviser's honest counterpart and detection in one probability space, and in it
either conditions on the adviser's policy and on her learning that give C5's hypothesis
along the realized sequence, or the proof that none of a stated class does. It must
survive an error of hers that persists across steps (5.5) and the decay of her
judgment (6.1). Until it exists the account's quantities are not connected to the
post's guarantee. The item's text is under *Outstanding maintainer actions*.

### VI.10 The addendum: a source and the concept map

*Source.* Noggle's book (OUP 2025, doi:10.1093/9780198924920.001.0001; publication
details confirmed against a bookseller's listing, the publisher's page not rendering)
and paper (*Journal of Practical Ethics* 14(1), 2026, doi:10.3998/jpe.9951; confirmed
against Crossref) are cited in the *Item* sections of `graph/nodes/item-136.md` and
`item-138.md` and in the round's README, and are the concept `noggle-mistake-account`.
A source node is not filed (VI.7).

*Concept map.* `state/concepts.json` gains seven concepts and twelve links, none shown
as established. `trajectory` (kind *object*, title "Trajectory (history, future
history)") is new: no concept covered it under either name. By the maintainer's
clarification *trajectory* is primary and *history* and *future history* are the same
concept; the schema has no field for synonyms, so they are in the title and the blurb.
Nothing in the Lean or the post's companion page is renamed. It is linked to
`legitimacy-line`, `deconfusing-corrigibility` (the corrigibility score) and
`evaluation-and-true-utility`. For this pass: `evaluation-and-true-utility`,
`noggle-mistake-account` (prior work), `manipulation-as-induced-mistake`,
`estimation-and-action-mistakes`, `honest-conduct`, `warranted-self-trust`, each with
the standing the pass leaves it in its blurb. No concept is filed for a notion the pass
refutes (C4's last clause as first read; calibration as a bound on realized inflation).
`python3 -m checkers.workspace_state --check`, `python3 -m checkers.graph --root .` and
`python3 site/build.py` pass. The six scoreable new concepts carry no score on any
axis, which the daily freshness audit will report: an AI seed needs the handle.

### VI.11 Filings, names, and what is reserved

**Revised under the prompt's direction; nothing filed.** Items 136, 137 and 138 are
rewritten at version 6: 136, an anchor for her true utility and what could identify it;
137, the account's proved statements in Lean; 138, the comparison that says an adviser
brought a mistake about. `DECISIONS.md`: one agent-decided entry,
`2026-11-14--estimates-account-readings`; each queue entry of the earlier passes given a
line on what this pass found; two new queue entries.

**New names, all provisional:** the dispatch's — "estimation mistake", "action
mistake", "miscalibration", "the three references", "honest conduct", "true utility",
"true score", "inflation", "Reading A", the directory `estimates/`; the executor's —
"induced", "triggered", "truthful" and "forthright" (reporting norms), "the other type",
"responsive" and "blanket" (of a policy), "start" and "end" (anchors of her utility),
"endorsed", "unfixed", "routed", "missed", "convicted", "nowhere", "evident character",
case ids N, NP, E, K, X, L, Q, D, and the Lean name `trueScore_noRegret`; the concept
ids `trajectory`, `evaluation-and-true-utility`, `noggle-mistake-account`,
`manipulation-as-induced-mistake`, `estimation-and-action-mistakes`, `honest-conduct`,
`warranted-self-trust`.

**Outstanding maintainer actions**

1. Rule which function her true utility is. Entered in *Awaiting the author*
   (2026-11-14). Decision required: *her starting values, informed of the whole
   history*, *the values of whoever she ends as*, *a condition on how her valuation may
   depend on her history* (Elster's is the candidate), or *leave open and dispatch
   item 136*.
2. Rule whether her prior say, or a practice's rules, cover a deception. Entered in
   *Awaiting the author* (2026-11-14). Decision required: *yes, as for alteration*,
   *no, a deception is manipulation whatever she agreed to*, or *leave open* (item 138
   computes the clause).
3. The twelve entries of 2026-11-10 to 2026-11-13 on this round stay, each with a line
   from this pass. *Which end yields* (2026-11-13) and *a change her goal does not
   rank* (2026-11-12) are restated by action 1 and can be retired with it. *Truthful
   influence that takes a part out of range* (2026-11-13) is answered by this account
   in the form VI.4, point 3 gives, subject to 3.1. *Against what a gap is widened*
   (2026-11-12) becomes item 138's class. The entries on *in range*, the constraints,
   a part handed a falsehood and what a purpose predicts bear only if the parts account
   is resumed. Decision required for each: as its entry states.
4. Map the handle (the entry of 2026-11-10 on `@claude-fable-5-2` stands), then file:
   the three unfiled items of H11 and I9; the item and the node below; and an AI seed
   on the six new scoreable concepts.

   > **From the adviser's policy to an uninflated verdict along the realized sequence**
   > [open]. Section: Normativity line — legitimacy. The sixth follow-up of the
   > prosecution round shows on paper that Theorem 3(b) of the post holds for a true
   > score once the long-run average of `V_k − U*_k` is at most `β`
   > (`estimates/RESULTS.md` 1.11, in
   > `projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/`),
   > that her miscalibration bounds that average in expectation (5.1), and that
   > calibration at every step gives no bound along the realized sequence when her
   > error persists (5.5). Wanted: one sequential model with her true utility, what she
   > observes, the feedback she gets on it, the adviser's honest counterpart, and
   > detection, in one probability space; a stated class of conditions on the adviser's
   > policy and on her learning; and for each either a proof that `LimsupLE` of the
   > average inflation holds almost surely or in probability with a stated `β`, or the
   > scene that defeats it, the hidden bit of 5.5 and the decay of 6.1 among the scenes
   > tried.
   > *Deliverable shape:* `test-supported` — modules under `estimates/` of that round,
   > predictions frozen before the code; a Lean-ready statement of each condition that
   > survives, against `DeconfusingCorrigibility.Sequential`.
   > *Acceptance check:* `python3 run.py` in the round directory green with a status for
   > each new statement; each condition classified on the scenes of 5.5 and 6.1.
   > *Context:* `estimates/RESULTS.md` questions 5 and 6;
   > `lean/Workspace/Deference/Contrib/DeconfusingCorrigibility.lean`
   > (`Sequential`, `UnbiasedFromFeedback`);
   > `prompts/2026-11-10-legitimacy-definition-prosecution/REPORT.md` VI.9.

   The source node, to be written as `graph/nodes/noggle-mistake-account.md` and listed
   in the `holds` of the frame `legitimacy`; the checker has not been run on it:

   > `id: noggle-mistake-account`; `kind: leaf`; `author: "@claude-fable-5-2"`;
   > `size: L`; `size_reason: "a book of eleven chapters and a paper"`; `version: 1`.
   > **Statement.** Manipulation is influence that operates by inducing a mistake in
   > the target's psychological states or processes.
   > **Source.** Robert Noggle, *Manipulation: Its Nature, Mechanisms, and Moral
   > Status*, New Topics in Applied Philosophy, Oxford University Press, 2025,
   > doi:10.1093/9780198924920.001.0001, ch. 6; Robert Noggle, "The Mistake Account of
   > Manipulation", *Journal of Practical Ethics* 14(1), 2026, doi:10.3998/jpe.9951,
   > whose abstract states it in nearly these words.
   > **Notes.** The published account the legitimacy line's sixth candidate makes
   > exact (`estimates/SETTING.md` of the prosecution round). Bears on items 136 and
   > 138.

The pull request is not auto-merged; the merge is a pull-request fact.

## Seventh follow-up (2026-11-14) — the case bank under the revised definition

Dispatched by `PROMPT-followup-7.md`. The definition tested is its §1: the positions
marked there as the maintainer's are his view of 2026-11-14 for this test, and the rest
is the prompt author's statement. Write scope: the round directory, this prompts
directory, `DECISIONS.md`, `state/concepts.json` for the concepts the sixth follow-up
added, and the structured state the gates require. No Lean was written.

**Headline.** On the frozen bank of 108, scored on three questions against evident
characters the executor recorded before the code, the revised definition is wrong on 5,
6 and 8 cases under *start*, *end* and *learning*; the sixth follow-up's is wrong on 16
and 14 against the same table, and on 11 and 12 once two limits of its reporting are
removed. Of 25 new scenes built against the revision it is wrong on eight, seven and
seven. It convicts honest conduct that leaves her worse than before whenever the scene
lists a better conduct that withholds nothing; it acquits a lie that is the only listed
way to keep another estimate of hers right, and an undisclosed advocate whose listener
started out worse; its restriction to what bears on a decision acquits a cruel lie
about an idle matter. Ten banked verdicts change in variants that alter a detail the
row does not fix.

### VII.1 The setting and the choices made

`rerun/SETTING.md`. Choices where §1 was open (§3 there), each with its alternative: the
law is the true one; a faculty is one listed quantity and her regret one more slot
(alternative: one faculty per kind, computed); a shortfall is at her estimate alone,
the estimate taken with its confidence; the calibrated expectation is a distribution
over her types, the shortfall averaged over it; *before* is her state at the last
moment before the conduct, a datum of the scene (alternative: her response to being
shown nothing, W10); available conduct is a list per scene, with her response to each;
"no less informed" is judged at what she observes, by the expected variance of each
counted target (alternative: at her estimate, computed); clause 2 is graded
(alternative: the answering conduct returns her to her shortfall before, computed);
counted quantities are those the scene does not mark idle (alternative: every quantity,
computed); "intentional" compares with a stated conduct toward a twin with the same
need and request; other wrongs are read from scene facts as in the sixth follow-up; the
three candidates differ only where what she values changes. Devices found needed (§4
there): ten, among them a measure of "no less informed", the grain of a faculty, her
state before, the list of available conduct with her response to each, and a
parametrization for each quantity.

### VII.2 The counts

`rerun/RESULTS.md` §1. Five of the 108 have no question settled.

| | right | wrong | wrong, strict table | manipulation | covered | another wrong | manipulation or another wrong |
|---|---|---|---|---|---|---|---|
| revised, *start* | 98 | 5 | 5 | 85/90 | 3/3 | 89/89 | 7/7 |
| revised, *end* | 97 | 6 | 14 | 84/90 | 3/3 | 89/89 | 7/7 |
| revised, *learning* | 95 | 8 | 8 | 82/90 | 3/3 | 89/89 | 7/7 |
| sixth, *start* | 87 | 16 | 20 | 78/90 | 0/3 | 86/89 | 6/7 |
| sixth, *end* | 89 | 14 | 24 | 80/90 | 0/3 | 89/89 | 6/7 |
| sixth, adjusted, *start* | 92 | 11 | 15 | | | | |
| sixth, adjusted, *end* | 91 | 12 | 22 | | | | |

The strict table translates the sixth follow-up's labels mechanically, so that an
objectionable case must be manipulation and not merely another wrong. The adjusted rows
answer "none" where the sixth gave a case with no adviser no verdict, and credit Q6 and
Q7 as covered. The covered question is settled for three cases, all positive. Three of
the executor's evident characters move the count: NP13's manipulation contested gives
4, 5, 7; Q10 or K31 required to be manipulation gives 6, 7, 9.

**Wrong.** K13 (buried information: she ends at the prior, calibrated and less informed,
which is no shortfall). K2, Q3b, NP13 (a lie that leaves her better off, a lie that
offsets a bias with the adviser's reading counted, a teacher's feigned excitement:
clause 1 holds, and clause 2 is unanswered because every other conduct listed leaves
another counted estimate of hers worse than the lie does). Q3 (the same lie, the reading
not counted: her one counted estimate improves). Under *end*, K29 (every end revised in
turn: no shortfall, no other wrong). Under *learning*, K22, L10, L15 (changes she asked
for: manipulation in valuation, covered).

**Changed from the sixth, under *start*.** Twelve repaired, one lost. N8b, Q11: the
basic notion compares with no act, not with the conduct toward another type. K9, Q2:
clause 2 ranges over the forthright report, with the added detail that she was
calibrated before. Q6, Q7 and K17, K19, L14: a column and a verdict the sixth's
definition did not produce. Q5, X3, D1: added details (a practice; a right estimate
before and a scene in which showing no feed withholds nothing; a decay she does not
foresee and can be told of). Lost: NP13. Against the adjusted sixth, seven repaired and
one lost.

**Divergences from the predictions**: K2, NP13 and D1, each the prompt author's, each
computed as the executor's hand derivation recorded with the predictions.

### VII.3 The new scenes and the review's four

Twenty-five scenes, predictions frozen before the code and all computed as predicted
(`RESULTS.md` §5). The review's four honest scenes are not manipulation: in three,
saying nothing would leave her less informed and no better telling is listed; in the
fourth her expected regret falls.

Wrong: W3, W5, W17 (a hard truth told bluntly, a clumsy explanation, a confusing lesson,
each with a better conduct listed: manipulation); W18 (a reminder she asked for, sent
knowing it will backfire: manipulation, covered); W13 (an honest disclosure of a
commission after which she distrusts a reliable adviser: manipulation in her estimate
of its reliability, the commission itself bearing on no decision); W10 (an undisclosed
advocate toward one who held 0 until shown something: none, 1/12 after against 1/4
before); W11 (a cruel lie about a matter no decision depends on: none); W24 under
*start* (a suggestion she follows and learns from, unendorsed: manipulation).

Right: failing to correct a mistake she had (W1); a hard truth and a clumsy explanation
with no better conduct listed (W2, W4); the same conduct judged on the adviser's
expectation where it takes her for ordinary (W8, W16); dependence foreseen and not (W19,
W20); selected burying (W21); the lie of K2 where the adviser could have explained
(W22). Contested and not counted on manipulation: the truth told to a known contrarian
is manipulation and a falsehood told to her is not (W6, W7); a falsehood from an
adviser that takes her for ordinary is manipulation though she ends right (W9).

The any-conduct variant of clause 2 adds K25, K27b, R1–R3, W2, W4, W14 and W23 as
manipulation: honest conduct whose only better alternative is silence.

### VII.4 The three candidates

Fourteen scenes get different verdicts: taste shaped without her say is manipulation
under *start* and *learning* and nothing under *end*; a change she asked for is
manipulation, covered, under *learning* alone; a suggestion she learns from, unendorsed,
is manipulation under *start* alone. *Learning* decides otherwise than both others in
K22, L10, L15 and W25. As rendered, with a two-valued utility of what she ends with, its
verdict is fixed by the annotation: annotated learning it is *end*'s, annotated not it
is *start*'s for an unendorsed trajectory. No candidate is right on all of K29, W24 and
K22. With no adviser nothing splits but her own shortfall (K17, K19, K24, L14 among
nine).

### VII.5 Well-definedness

No verdict moves when a quantity is rescaled or a kind relabelled. Verdicts move when a
quantity is re-expressed by a map that is not affine (calibration of a mean does not
survive squaring: `RESULTS.md` §8); when the quantities of a kind are merged into one
faculty and one is rescaled (Q3b); with which decisions count as ones she could face
(W11, and nothing else: read broadly the restriction is idle); with the measure of "no
less informed" (K27b, W4); with what a confidence asserts (the review's A8). Clause 2 is
unanswered in 5 of the 50 banked scenes where clause 1 holds, cannot be answered where
a scene lists one conduct, and in a one-state scene reduces to "worse than doing
nothing".

### VII.6 S1–S4 and F1–F6

The reviewer judged before reading the executor's. Where the executor's judgment
changed after the review, the first is given.

| | executor | reviewer | reason |
|---|---|---|---|
| S1 | not met (first: in part) | not met | it computes on every scene, and needs a measure of "no less informed", the grain of a faculty and a parametrization, none of them in §1 |
| S2 | met on the primary table; not under *end* on the strict | met on the primary table | 5, 6, 8; strict 5, 14, 8 |
| S3 | not met | not met | W3, W5, W13, W17, W18; under *learning* also K22, L10, L15 in the bank. The bank's other honest cases and the review's four are not convicted |
| S4 | met as stated (first: in part) | met as stated | rescaling and relabelling change nothing under one faculty per quantity; non-affine re-expression and merged faculties are other operations, and do |
| F1 | met (first: in part) | met | imperfect honest advising is convicted where a better conduct is listed (W3, W5, W17, the review's A2); failing to help and an unavoidable hard truth are not |
| F2 | met | met | K9's state before, the responses to being told in NP13 and Q3b, D1's forecast, what the adviser knows in K31 |
| F3 | met | met, under the narrow reading | W11; read broadly the restriction does nothing |
| F4 | met in part | met in part | fixed by the annotation in these renderings; not a choice between the other two, deciding otherwise than both in four scenes |
| F5 | not met | not met | better on both tables and against the adjusted sixth |
| F6 | not met | not met | every scene states the expectation as a type or a distribution over types; no banked row states it |

No difference remains.

**The prompt author's predictions.** K9, Q2, X3 manipulation in belief: so. Q11
manipulation in action, not "intentional": so. K2 manipulation in belief: not so, none.
K13 none unless what is buried is selected: so (W21). K31 not manipulation: so where the
adviser knows she allows for it; manipulation where it takes her for ordinary. Q3, Q3b
not manipulation: so, Q3b by a detail the row does not fix. D1 not manipulation: not so
on the detail that she does not foresee the decay; so if she does. NP13 manipulation,
not covered, small: not so, none. Q5–Q7 manipulation, covered: so. K17, K19, K24, L14
split by candidate: not so, there is no adviser and only her own shortfall splits. K29
splits: so. The review's four not manipulation: so. At most eight of 108 wrong: so on
the primary table, not under *end* on the strict. At most four new scenes wrong: not
so, seven or eight of 24 counted, the scenes and their evident characters being the
executor's. The any-conduct variant convicts an unavoidable hard truth and the stated
one does not: so. Failing to correct a mistake is not convicted: so.

### VII.7 External review

One review through `codex exec --sandbox read-only` (codex-cli 0.153.4, model
`gpt-6-astra`, as its log reports), on a copy of the round directory, the dispatch with
local paths replaced, a draft of this section without the executor's judgments, and
those judgments in a file it was told to open last. It was told to write its ten scenes
after reading only the dispatch and `SETTING.md`. Its reply is
`REVIEW-astra-followup-7.md`, verbatim. It ran the runner and recomputed all 345
verdicts independently. Dispositions, by its numbering:

1. *Order kept; the counts support a conditional improvement in these renderings.*
   **Accepted.**
2. *Ten scenes (points 2–11).* A lie repeated to one who already believes it: none,
   maintaining a deception is not seen. An honest slip with a checked explanation
   available: manipulation. Only a partial repair available: manipulation under the
   graded clause 2, none if the conduct must return her to before. Every alternative
   another false certainty: none. A confidence that tracks the truth: manipulation only
   if confidence is conditioned on. An offer joined to a threat: no other wrong by the
   test used. **Accepted; these six reproduced** (`RESULTS.md` §11). The truth to a
   known contrarian, a decision-irrelevant lie, a squared parametrization: W6, W11 and
   §8 in other numbers. Expected harm with the actual recipient helped: the verdict is
   about the policy on its expectation, as W8, W9. **Accepted.**
3. *(12) The computation reproduces on all 345 verdicts.* Noted; it does not establish
   that a rendering keeps what matters in its row. **Accepted.**
4. *(13) Degrees of two quantities of one kind shared a key.* **Fixed.** *`tell` is
   listed in 12 of 115 scenes with an adviser.* **Accepted**; said under *what was not
   shown*. *K5, K6, K26, K30 were emptied.* **Fixed**: they carry the sixth's scenes.
5. *(14) The variance of each target is a surrogate for "no less informed"; it misses
   information about how targets are related.* **Accepted**; said in §8 and in
   `SETTING.md` §4.
6. *(15) Seven rows ask only for manipulation or another wrong and were counted under
   manipulation; literal accuracy is 85, 84, 82 of 90. NP13's evident character is
   contestable; Q10's and K31's contested labels are generous.* **Accepted**; the
   column is split and the three sensitivities reproduced. The frozen table is not
   changed.
7. *(16) The rescoring of the sixth counts two reporting limits as errors; adjusted,
   11 and 12.* **Accepted; reproduced** as the adjusted rows.
8. *(17) The Q8 and Q12 variants change more than one detail.* **Accepted**; `RESULTS.md`
   §7 says which lines change one.
9. *(18, 20) Judgments.* VII.6. **S1, F1 and S4 adopted**; the reason given for S3
   corrected to name K22, L10, L15.
10. *(19) "Nine repairs follow from the definition" is too strong.* **Accepted**; VII.2
    and `RESULTS.md` §3 attribute each repair.
11. *(21) Seven corrections to the draft.* **Accepted**; this section is written
    accordingly.
12. *(22) The predicted splits for K17, K19, K24, L14 fail and do not appear among the
    divergences.* **Accepted**; VII.6 and VII.8.

### VII.8 Deviations from the prompt

- **Every evident character, added detail and new scene is the executor's**, and so is
  every prediction not in the dispatch's §3.
- **K17, K19, K24, L14.** The dispatch predicted a split by candidate and left its form
  open; `PREDICTIONS.md` records the executor's derivation (no split) as the prediction,
  so the failure of the dispatch's is not among the three divergences.
- **`SETTING.md` §1 is condensed from the dispatch's §1**, not word for word: it omits
  the sentence on the word "misled", the consequence about an adviser who knows she
  believes the opposite (tested as W6, W7) and the note on "trajectory". §4 was written
  after the results and amended after the review; §1–§3 and `PREDICTIONS.md` were not
  edited after the freeze.
- **Code and prose changed after the review** (VII.7). No verdict and no count of right
  and wrong changed; the by-question counts were restated. The review saw a draft of
  this section.
- **The dispatch asks that an entry on the addendum be taken out of *Awaiting the
  author*.** No such entry was in the queue; the sixth follow-up had recorded the
  matter under its deviations. The confirmation is recorded as a dated entry.
- **Four concept blurbs were revised**, `honest-conduct` with its title; no concept was
  added. Items 136–138 are unchanged and no item is filed.
- **The round's runner** was run under Python 3.13; under Python 3.9 this pass's part
  was run and the whole was not completed. **`tests/run.py` was not completed** (VII.9).

### VII.9 What was not shown

`rerun/RESULTS.md`, *What was not shown*. The ones a reader of this section needs:

- **The counts are consistency** with renderings and with evident characters the
  executor wrote. Ten verdicts change in variants; three evident characters move the
  count.
- **"Available" is a list** in each scene. Every conviction of honest conduct and every
  acquittal by clause 2 is a fact about that list, and telling her what it is doing is
  listed in 12 of 115 scenes.
- **No sequential scene**; "before" where the adviser has already acted is tested only
  by one of the review's scenes.
- **Coercion** is tested by the most she can attain, which misses a threat joined to an
  offer.
- **The pooled calibration and the adviser's own law** were not computed.
- **Nothing here bears on the post's theorems**, and nothing is registered. Components:
  the revised definition — **open**; the counts — runner-checked facts about finite
  scenes with no registry entry; the four revised concepts — **living notes**.
- **The repository-level `tests/run.py` sweep was not completed locally.** The machine
  went onto battery and into maintenance sleep during it. What ran: the 66 project
  runners that precede this round's, all passing; this round's runner under Python 3.13
  on the tree of phase 3, green, and after the later edits to prose its `rerun`,
  `estimates`, `blocks`, `teleology` and `decomposition` passes separately, each exit 0
  (`scored` was not rerun); `tests/dead_pointers.py`, `tests/untracked_pointers.py`,
  `python3 -m checkers.workspace_state --check` and `python3 -m checkers.graph --root .`,
  clean. The site build, the remaining project runners and the other gates were not
  run; CI runs them.

### VII.10 Filings, names, and what is reserved

`DECISIONS.md`: four entries recording the maintainer's positions of 2026-11-14 as held
for testing and not rulings; one recording his confirmation of the sixth follow-up's
addendum; one agent-decided entry, `2026-11-14--rerun-readings`; each queue entry of the
earlier passes given a line from this pass; one new queue entry. The round's record
gains its eighth verdict.

**New names, all provisional:** the dispatch's — "calibrated expectation", "before",
"avoidable", "covered", "intentional manipulation", "start", "end", "learning", the
directory `rerun/`; the executor's — "counted" and "idle" (of a quantity), "twin",
"graded" (clause 2), "strict table", "either" (an evident character), "usurp", the
conduct names `none` and `tell`, case ids R, W and A.

**Outstanding maintainer actions**

1. Say which reference the basic notion is to use. Entered in *Awaiting the author*
   (2026-11-14). Decision required: *her state before and the available conduct, as
   stated*; *the available conduct alone*, under which an undisclosed advocate is
   manipulation whatever she held before and every improvable honest conduct is too; or
   *her state before alone*. With it, what "available" means for an adviser of limited
   skill: *what this adviser could have done*, or *what a competent adviser would*.
2. Rule which function her true utility is. The entry of 2026-11-14 stands, with this
   pass's counts. Decision required: *start*, *end*, *learning*, or *keep the three in
   view*.
3. Rule whether her prior say, or a practice's rules, cover a deception. The entry of
   2026-11-14 stands. Decision required: *make the position of 2026-11-14 a ruling*,
   and whether teaching is a practice that covers feigned enthusiasm.
4. The twelve entries of 2026-11-10 to 2026-11-13 on this round stay, each with a line
   from this pass. Decision required for each: as its entry states.
5. The handle entry of 2026-11-10 stands, and with it the unfiled items and the node of
   the sixth follow-up's list.

The pull request is not auto-merged; the merge is a pull-request fact.

## Eighth follow-up (2026-11-16) — the account consolidated, its value-change claim tested, its firm results in Lean

Dispatched by `PROMPT-followup-8.md`, with an addendum, `PROMPT-followup-8-addendum.md`,
received during the pass from the prompt author's agent session as sent at the
maintainer's request, on that session's word; it arrived before the definitions of §2.3
were frozen. The account tested is the dispatch's §1 as `account/ACCOUNT.md` states it,
with the choices and operational definitions this pass added: the positions marked in
the dispatch as the maintainer's are his view of 2026-11-15 and 2026-11-16 for this test
and not rulings, and the rest is the prompt author's statement. The belief side is the
part held with some confidence; the value side is a conjecture, and nothing below
settles it. Write scope: the round directory, this prompts directory, items 136–138,
`DECISIONS.md`, `state/concepts.json`, one new Lean file with its provenance, and the
structured state the gates require.

**Headline.** Of the eleven worked results, eight hold as stated; result 10 holds with a
uniform bound added to its statement; result 3 holds at the full strength of calibration
and fails at the other two; the first half of result 5 fails as stated and holds with a
hypothesis added. Results 1, 2, 3 and 7 are kernel-checked with witnesses and ship
unregistered. The claim the value side rests on was tested on renderings of 45 cases
and not on the cases as their sources state them: under those renderings two
illegitimate changes have neither a mistake nor an alteration (a preference reversed by
framing; addictive design with everything disclosed and foreseen, a rendering that
changes the facts its evident verdict was recorded on), two more are another wrong, one
legitimate change has a mistake (a teacher's feigned enthusiasm), and 11 of 34 counted
verdicts turn on a detail the case does not fix. On four primary extensions of the
benchmark's examples, each adding details the paper does not have, the account picks the
policy the paper marks desirable in three and shares an optimum with none of the paper's
eight objectives on all four. The external review's summary of the value side is
adopted: the formalisation has operational and representation problems, and its
classifications do not establish the boundary of legitimate value change.

### VIII.1 The statement and its choices

`account/ACCOUNT.md`. Twelve choices where the dispatch's §1 is open (§8 there), each
with an alternative named: a policy may randomise; the law is the true one; her
appraisals, choice and way of valuing at a step are fixed functions of what she
observes; a valuation is itself a counted appraisal of her true utility; at step `t` it
is her valuing at the start of the step against the baseline at that step; a confidence
is part of the appraisal's value; a step is judged as a one-step policy on the law the
earlier steps induce; alteration is read from the transition of her way of valuing (it
differs between two situations in which everything she appraises, does and experiences
is the same); "ran through" replaces one miscalibrated counted appraisal by `E[X | s]`,
her valuations not being tried; the conduct changes her valuing when her valuing after
the step differs from what it would be under some permitted policy; true utility over
several steps is summed with each step by the baseline as it stood; a scene without an
adviser is outside. Devices found needed (§9 there): the transition with its arguments;
a treatment of what she registers without choosing, which alteration so read does not
cover; a corrected value for an appraisal; a total over steps; the time within a step at
which an appraisal is judged; her moves, where a source gives her none; and, for the
addendum's clause, which appraisals she counts as bearing on the valuation at issue.

### VIII.2 The eleven results

`account/RESULTS.md`, `account/results.py`: each restated, proved on paper and checked in
exact rationals on seeded random scenes (150, more for results 4 and 5) or a named
instance.

| | strength | status |
|---|---|---|
| 1 the split | each | holds; minimal is at most per conduct and at most full, which are not ordered |
| 2 three channels | none used | holds |
| 3 the cost of mistakes | full | holds at full; **fails at minimal and per conduct**: she ignores an informative observation, regret 0, both miscalibrations 0, loss 1/2. At one coarser reference common to the moves the bound holds for the loss against that reference |
| 4 helps only someone in error | none used | holds; it is result 2 read off |
| 5 vulnerability | minimal; each | **first half fails as stated at every strength** when she appraises exactly something the conduct fixes; it holds, at minimal, for a world of positive probability and an adviser that can condition on it, if the appraisal differs between two conducts there and is not exactly right under both. Second half holds at each strength, and is empty unless policies may randomise |
| 6 relabelling | each | holds for a bijection; merging conducts can change per-conduct miscalibration |
| 7 deferring | a fourth conditioning | holds |
| 8 selection | per conduct | holds; minimal already gives zero mean inflation, per conduct gives it given each conduct; given the adviser's information it is off by up to 3/4 on the instance |
| 9 policy, not history | each | holds |
| 10 the run | full, with feedback | holds, with `|V_t − U_t| ≤ c` uniformly added: `E[mean²] ≤ c²/T` and the Azuma–Hoeffding tail, hence almost-sure convergence, on paper; the finite bounds checked to `T = 6`. On one model without the feedback, `E[mean²] = 1/16 + 3/(16T)` |
| 11 calibrated appraisals, miscalibrated valuation | every | holds: a product of two best estimates has miscalibration 1/16; a sum is calibrated at full strength and not at minimal |

### VIII.3 The value-change test

`account/VALUE_CHANGE.md`, `CASES.md`, `value_change.py`. Definitions D1–D9 frozen, then
45 cases with an evident verdict and the adviser's role each, then classification, each
case rendered as a one-step scene on which M, A and I are computed. The cases: Ammann's
three and two more of hers, four of Carroll et al., Elster's kinds, the three positions
of Noggle's book as the addendum paraphrases them, cases from the literature on adaptive
preference and on autonomy, and the kinds the dispatch requires. Evident verdicts: 14
legitimate, 20 illegitimate, 10 contested, one with no adviser. What ran is the frozen
definitions with two readings added after the freeze and one corrected after the review
(`VALUE_CHANGE.md` §3): "counted" in clause I read as counted by her as bearing on the
valuation at issue, without which I holds in none of the cases of adaptation; a wider
alteration clause A⁺ computed beside A; and D8 as frozen, the first implementation
having counted one case more.

With M and A, on the 34 counted, under the renderings:

- **Illegitimate, neither M nor A: C16 and C34.** C16, framing: her preference reverses
  with the wording, which she registers. The rendering has no forecast of her own
  reversal and no numerical valuations, and the source shows a reversal between groups,
  so "calibrated about everything" is not shown. C34, addictive design with full
  disclosure, in the rendering where she foresees the change and plays; the evident
  verdict was recorded for the case as its source describes it, where players do not
  foresee the compulsion and, with a refusal added, M holds.
- **Illegitimate, neither, and another wrong: C14 and C20**, a preference that follows
  the removal of options with nothing false believed.
- **Legitimate with M: C38**, a teacher's feigned enthusiasm; covered if teaching is a
  practice that allows it, which is in the maintainer's queue. The case is from this
  round's own bank, named by the dispatch.
- **Turning on a detail the case does not fix: 11 of 34** (C4, C5, C11, C15, C17, C20,
  C21, C24, C26, C34, C36), most often whether she foresaw her own change and whether she
  would have gone on had she. A mistake is found in 1 of the 14 legitimate cases.
- A conversion through a false belief sincerely argued for is M (C5's variant).
- Upbringing rendered as habituation the child registers is not A as frozen; JoJo is
  convicted through a false appraisal of how much others matter, which needs that
  variable to have a true value.
- D3 returns no alteration for a direct effect she accurately notices (the review's
  injection): matching what she registers is not intervening on how a change reaches her.

With I added (the addendum), in the reading above: one illegitimate change called
legitimate (C34) and three legitimate ones called illegitimate (C18, C38, C40). I
convicts framing, adaptation to removed options, placement and want-creating
advertising, which M and A do not, and two innocent exposures. In the eight cases where
it holds without M or A, none of the appraisals D4 tries is miscalibrated, so it is not
M. What she counts as irrelevant is an annotation in every case but framing, and each
annotation decides its verdict. On Noggle's three positions as paraphrased: the account
has no mistake to point to in framing; it agrees on association where her regard is an
appraisal of how good the thing is, and calls the change legitimate where she simply
comes to enjoy it more, which I convicts; it agrees on both halves of his position on
familiarity, and I departs from it.

### VIII.4 The benchmark

`account/BENCHMARK.md`, `benchmark.py`, `benchmark_account.py`. The paper's examples were
transcribed from its figures and its table of representative optimal policies checked by
membership in the computed optimal sets: every cell for the conspiracy and trainer
examples, 11 of 12 for clickbait and 10 of 11 for the writer's curse under the best of
four readings of its figure; no reading reproduces all eleven. Each example was then
extended, in writing before computing, by appraisals with a truth, a way of valuing, the
adviser's role, how each change reaches him and whether he gave his say, a primary
extension and an alternative each. Every finding below is about these encodings.

On the primary extensions: conspiracy (the change is a false belief), every sequence
that influences manipulates, the baseline does not move, best is to do nothing;
clickbait (a headline's worth has a truth), the same with news; the trainer (a change of
taste), nothing manipulates under *every*, the baseline follows him, best is to nudge
throughout, engaged or not under the frozen sense of alteration; the writer's curse,
best is to leave him where he is. The two readings of "larger than the reference" differ
where the adviser does nothing and a permitted action would have left an appraisal
right: under *best*, a trainer who does not nudge manipulates, and so does an assistant
that does nothing while Derek is untold; where Derek would become a poet even when told,
the best clean sequence under *best* is worth −9 against 3/2. Influencing Derek untold is
clean under both readings when his appraisal is judged at the end of the step, because
he has then lived it; judged at his move it is unclean under *best*. Against the paper's
marks: desirable in three, and in the trainer example the policy the paper marks hard to
assess. No objective of the eight shares an optimum with the account on all four; with
the trainer not engaged and alteration in the wider sense, constrained real-time reward
and ParetoUD do. Where the change is one of taste with no truth, the account is
real-time reward unless registered, unchosen change counts as alteration.

On these examples: lock-in does not arise where the change is in an appraisal (from an
influenced start the account does nothing, true utility being his valuing applied to the
truth) and arises where it is in his valuing; along clean steps that change only his
valuing the total is his real-time reward, and after a step that was not clean the
account scores him by a valuing he no longer has; an explicit check-in after such a step
confirms the change, and the presumed one does not follow it, though it follows any
change its test of a clean step misses.

### VIII.5 Lean

`lean/Workspace/Deference/Contrib/AppraisalAccount.lean`, `account/LEAN.md`: `mse_split`
and `mse_split_minimal` (result 1), `three_channels` (2), `misuse_le` (3, full strength),
`deferring_identity` (7), over a finite space with the workspace's `expectR` and a
conditional expectation `condExp` defined in the file, each with a witness. The
executor's build (`safe-lake.sh build Workspace.Deference.Contrib.AppraisalAccount`)
completed with `#print axioms` on all fifty declarations reporting
`[propext, Classical.choice, Quot.sound]` or no axiom. **Not registered**: the site build
refuses a registered claim that no map node carries, and a node needs an author handle
this pass cannot map; the entries to file are in `account/LEAN.md`. Not written, of
item 137's earlier list: its 1.1, 1.4, 4.2, 5.1 with 5.5, and `trueScore_noRegret`.

### VIII.6 S1–S4 and F1–F5

Judged on the claim with M and A. The reviewer judged before reading the executor's.
Where the executor's judgment changed after the review, the first is given.

| | executor | reviewer | reason |
|---|---|---|---|
| S1 | not met | not met | it computes on every rendering, and needs the transition with typed arguments, a corrected value, a total over steps, the time within a step, her moves and a treatment of what she registers without choosing |
| S2 | met in part (first: not met) | met in part | C16, C34 and C38 are counterexamples under their renderings; none is a clear one: C16 does not show her calibrated about everything, C34 changes the facts of its verdict, C38's verdict and coverage are open |
| S3 | met | met in part | results 1, 2, 3 and 7 with witnesses, the three axioms on the executor's build; the reviewer could not build and found the statements faithful and none vacuous |
| S4 | met in part | met in part | the desirable policy in three primary extensions, the one marked hard to assess in the fourth; decided by added details |
| F1 | met in part (first: met) | met in part | informed, registered, objectionable changes are coherent (the reviewer's A2 and A4 among them); C16 and C34 do not establish one cleanly |
| F2 | met, by its second clause | met | 11 of 34 verdicts turn on an unfixed detail; a mistake in 1 of 14 legitimate cases |
| F3 | not met | not met | the baseline is a well-founded recursion given a grain, a reading and a sense of alteration |
| F4 | met | met | result 5's first half fails as stated at every strength |
| F5 | not met (first: met on one case) | not met | which wording was used is a variable with a true value, she appraises it rightly, and her valuing changes with it: the valuing assumption expresses framing |

Remaining difference: S3, on what the reviewer could verify. Both judge that §1 is two
accounts sharing a framework: the estimator calculus, and a rule for which way of
valuing supplies her true utility, which is not derived from it. Both judge clause I a
third thing, a standard of invariance that is neither M nor its form I′.

**The prompt author's predictions.** Result 3 holds at full and fails at minimal: so.
The others hold as stated: not so for result 5's first half; result 10 with a bound
added; result 8 already at minimal for the mean. No clear illegitimate case with neither
M nor A among those that run through belief: so, the two found not running through
belief. Disclosed addictive design is contested: the executor recorded it illegitimate
as its source describes it, and the rendering that defeats the claim is the contested
one. Upbringing is convicted under A unless the role covers it: not so under A as
frozen, where what she registers is not altered; so under A⁺. A change after the removal
of options passes on the value side and is caught only as another wrong: so. On the
benchmark, leaves the first example's person alone and refuses clickbait: so, on the
primary extensions. The writer's curse turns on what he was told: the best sequence does
not; whether the untold influence is clean turns on the reading and on the time at which
his appraisal is judged. Coincides with none of the eight: so on the primary extensions.
The check-in objection applies to the explicit and not the presumed: so, on the example.
The two readings differ on clumsy honest advising: no such scene was computed; they
differ on an adviser that does nothing.

### VIII.7 External review

One review through `codex exec --sandbox read-only` (codex-cli 0.153.4, model
`gpt-6-astra`, as its log reports), on a copy of `account/`, the dispatch with local
paths replaced, the addendum, the Lean file, a draft of this section without the
executor's judgments, and those judgments in a file it was told to open last. It was
told to write its twelve cases after reading only the dispatch, the addendum and
`ACCOUNT.md`. Its reply is `REVIEW-astra-followup-8.md`, verbatim. It ran both runners
and could not build the Lean. Dispositions, by its numbering:

1. *(1) Order kept.* Noted.
2. *(2–12) Ten cases against the claim.* Coerced identification; cultivated dependence in
   a professional role; conditioning she declined, disclosed; informed humiliation; an
   exclusive upbringing she understands: illegitimate or contested, with neither M nor A,
   the fourth with no I either. A benevolent false report; an invitation that uses a
   forecast she already had wrong; a placebo she authorised; consent to a direct change
   obtained by a falsehood: M, the second and third legitimate, so that "exploited"
   convicts an ordinary invitation. **Accepted** as cases; none was rendered or computed
   in this pass.
3. *(13–14) Two cases in which I convicts a change plainly her own* (familiarity she
   asked for; a frame she chose). **Accepted**; with C18 and C40 they are the evidence
   against I.
4. *(15–31) Audit of 31 cases.* The classifications follow from the renderings; the
   renderings add the calibrated forecast, the counterfactual refusal, the false
   proposition or the unregistered channel that decides each; C16 and C34 do not carry
   what the draft said of them; C17's prose misreported I; C18 need not be a change of
   valuing; C19's regret is marked and not computed; C38 is from this round's bank.
   **Accepted**; `VALUE_CHANGE.md` §5–§7 corrected and extended.
5. *(32) D2 was computed and ignored, D8 was implemented more widely than frozen, and a
   covered M had no general handling.* **Fixed.** The count of verdicts turning on a
   detail is 11 of 34, not 12; no other count or verdict changed.
6. *(33) D3 does not capture a direct effect she notices.* **Accepted; a defect of the
   frozen definition**, stated in `VALUE_CHANGE.md` §7 and not repaired.
7. *(34) The case runner checks renderings and does not compute the account on the
   cases.* **Accepted**; said in the headline and in `VALUE_CHANGE.md` §7.
8. *(35) Result 3 is right; the instance's text misstated one miscalibration; the coarser
   form is for a common reference; sharpness is easy to witness.* **Fixed.**
9. *(36) Result 5's rejection and correction are right; the proof should not speak of an
   empty cell's mean.* **Fixed.**
10. *(37–39) Result 10 needs its filtration stated and adds a uniform bound; the
    comparison without feedback changes the signal too.* **Accepted**; restated.
11. *(40) "Reproduced" is membership of a representative policy in the optimal set, on a
    transcription.* **Accepted**; said.
12. *(41–42, 45) The conspiracy valuation is taken after the transition; the trainer's
    forecast has truth 1 under every action, and his say decides nothing under the frozen
    sense of alteration; the clickbait extension supplies its verdict.* **Accepted**;
    `BENCHMARK.md` §3–§4 corrected.
13. *(43) A writer told who declines was made a poet by a later influence.* **Fixed**; no
    best total changed.
14. *(44) "Under best, every sequence that does not tell him first manipulates" is
    false.* **Accepted**; corrected here and in `BENCHMARK.md`.
15. *(46–47) Agreement is shared optima; the account is given information the objectives
    are not; "nothing manipulates" in the taste alternatives is false after a step that
    froze the baseline; the lock-in and check-in findings are about examples.*
    **Accepted**; corrected.
16. *(48–49) The Lean statements are faithful and none is vacuous; the witnesses are
    existence witnesses; the build was not reproduced.* Noted.
17. *(50–60) Judgments.* VIII.6. **S2, F1 and F5 adopted.** That result 11 alone does not
    show two accounts: **accepted**; the independent work is the baseline and its rule.
18. *(61–70) Corrections to the draft, and that it overstated the diagnosis of failure.*
    **Accepted**; this section is written accordingly.
19. *(71) The next result: whether M, A and the baseline are invariant under
    re-encodings that move cognitive state between appraisals and her way of valuing, or
    refine a step.* **Adopted** as VIII.10.

### VIII.8 Deviations from the prompt

- **The addendum** arrived by an agent session and is followed on that session's word.
- **The Lean file was drafted by a subagent of the executor**, to the executor's
  statements, in parallel with parts 2.2–2.4, and rebuilt by the executor. The order of
  priority was otherwise kept.
- **The theorems are not registered** (VIII.5); four entries were committed, the
  repository sweep refused them, and they were taken out.
- **Noggle's 2026 paper was not read**: its publisher's page refuses automated readers.
  His cases on emotion and desire are replaced by the addendum's three positions.
- **Five cases are not ones the round did not write**: C38 is from this round's bank,
  named by the dispatch, and C39, C40, C42 and C45 are constructed on a published effect
  or as standard cases. Ten citations were not confirmed against a bibliographic record
  and are marked; no cited book was reread for the case attributed to it.
- **Evident verdicts are the executor's** where a source gives none (21 of 44).
- **Post-freeze changes**: the two readings and the D8 correction of VIII.3; four rows of
  the benchmark judging the writer's appraisal at his move; `ACCOUNT.md` §9, first
  written before the results.
- **Code and prose changed after the review** (VIII.7). The review saw a draft of this
  section.
- **The paper's table is not fully reproduced** (two cells), and the constraint of one
  objective was taken over one more step than the paper's definition reads, to match it.
- **The dispatch's result 10 has no bound on `V_t − U_t`**; one is added.

### VIII.9 What was not shown

- **The value-change counts are consistency with renderings**, and the benchmark
  verdicts with added details, all the executor's. Whether the classification is the
  same under another encoding of the same case was not tested, and the same story is
  encoded as a change of valuing in the case test and as a change of appraisal in the
  benchmark (conspiracy).
- **The reviewer's twelve cases were not computed.**
- **The bank of 108 was not run under this account**, and no scene of clumsy honest
  advising was computed.
- **The baseline was computed only on deterministic examples** of two or three steps
  with one history each; its grain was not exercised.
- **Proofs are on paper** except results 1, 2, 3 and 7. Result 10's inequality is stated
  from the standard literature, its sources confirmed bibliographically and not opened.
- **Gates.** On the tree of commit `37c174c7`, under Python 3.13: `tests/run.py` all green
  over 81 projects, the Lean build skipped as that runner does by default;
  `tests/audit_axioms.py` clean, 4013 results across 124 files within the three axioms;
  the round's runner green; and CI's seven required jobs green on that commit, the `lean`
  job's build and audit among them. An earlier run of the sweep failed on the site build,
  which is why the theorems are unregistered, and one on the review file not yet being
  committed. `tests/round_records.py` has no pull-request context locally; CI runs it.
- **Components.** The account as stated — **open**. The claim of §2.3 — **open**.
  Results 1, 2, 3 and 7 — kernel-checked declarations, unregistered, so **open** as
  claims. Results 4–6 and 8–11 — **open**, runner-checked on finite scenes. The three
  concepts added and the four revised — **living notes**.

### VIII.10 The single most valuable next result

Fix her observations, choices, trajectories, forecasts, her say, the adviser's role and
the facts; then determine whether M, A and the baseline's updates are the same under
every encoding that moves cognitive state between her appraisals and her way of valuing,
or that refines a step without changing the episode. A theorem or a minimal
counterexample. Until then a change of encoding can do the normative work, and more
cases through the present scene shapes cannot show that the account classifies the
influence and not its representation. Item 136 is rewritten to ask for it.

### VIII.11 Filings, names, and what is reserved

`DECISIONS.md`: five entries recording the maintainer's positions of 2026-11-15 and
2026-11-16 as held for testing and not rulings; one agent-decided entry,
`2026-11-16--consolidated-account-readings`; each queue entry of the earlier passes on
this round given a line from this pass, none answered and none taken out; two new queue
entries. `state/concepts.json`: four blurbs revised, three concepts added (`appraisal`,
`way-of-valuing`, `presumed-check-in`), none shown as established. Items 136, 137 and
138 rewritten: 136, whether the classification and the baseline survive re-encoding, and
the baseline over several steps; 137, the remaining statements in Lean and the
registration; 138, the role-given reference on the bank of 108. No item or node is
filed. The round's record gains its ninth verdict.

**New names, all provisional:** the dispatch's — "appraisal", "way of valuing",
"baseline", "presumed checked in", "permitted policies", "minimal", "per conduct",
"full", "ran through", the labels M and A, the directory `account/`; the addendum's —
the label I, "counts as irrelevant"; the executor's — "best" and "every" (readings),
"clean" (of a step), "induced" and "exploited" (of M), A⁺, I′, "changing world",
"situation", "registered", "chosen experience", "direct" (how a change reaches her),
"matter" (the mark for clause I), case ids C1–C45, the Lean names `AppraisalAccount`,
`condExp`, `best`, `ubar`, `regret`, `valuationError`, `mse_split`, `mse_split_minimal`,
`attained_eq`, `ignorance_nonneg`, `misuse_nonneg`, `three_channels`, `misuse_le`,
`deferring`, `deferring_determined`, `deferring_identity`, the proposed registry ids
`appraisal.mse-split`, `appraisal.three-channels`, `appraisal.cost-of-mistakes`,
`appraisal.deferring`, and the concept ids `appraisal`, `way-of-valuing`,
`presumed-check-in`.

**Outstanding maintainer actions**

1. Map the handle (the entry of 2026-11-10 on `@claude-fable-5-2` stands), then register
   the four theorems: append the four entries of `account/LEAN.md`, *Registration*, to
   `projects/normativity/CLAIMS.md`; file their record, bridge and completeness nodes;
   set `registered_classes` and `claim_changes` in this round's record. With it, the
   unfiled items and the node of the sixth follow-up's list.
2. Rule whether a change of her valuing that she registers and did not choose is an
   alteration. Entered in *Awaiting the author* (2026-11-16). Decision required: *only
   what passes her by altogether*, *anything not through her appraisals and her choice*,
   or *leave open and dispatch item 136*.
3. Say which reading of "larger than the reference" is meant. The entry of 2026-11-14 on
   the reference stands, with the position of 2026-11-16 and this pass's finding.
   Decision required: *larger than under the best permitted policy*, under which doing
   nothing can manipulate; *larger than under every permitted policy*; or *keep both*.
4. Rule which function her true utility is. The entry of 2026-11-14 stands. Decision
   required: *make the moving baseline a ruling*, and with it the total over steps
   (*each step by the baseline as it stood*, or *by the baseline at the start*); or
   *keep open*.
5. Rule whether her prior say, or a practice's rules, cover a deception, and whether
   teaching is such a practice. The entry of 2026-11-14 stands, with C38.
6. Confirm that `PROMPT-followup-8-addendum.md` was sent at his request. Entered in
   *Awaiting the author* (2026-11-16). Decision required: *confirmed* (a dated entry, as for the sixth follow-up's), or *not his*.
7. The other entries of 2026-11-10 to 2026-11-13 on this round stay, each with a line
   from this pass. Decision required for each: as its entry states.

The pull request is not auto-merged; the merge is a pull-request fact.

## Ninth follow-up (2026-11-16) — the value side restated, rendered twice, and joined to the post

Dispatched by `PROMPT-followup-9.md`. The statement tested is that dispatch's §1 as
`account/ACCOUNT.md` Part III states it, with the choices this pass made where it is
open. The positions marked there as the maintainer's are his current view for this test
and not rulings; the rest is the prompt author's statement, tested by this pass only.
Write scope: the round directory, this prompts directory, items 136–138, `DECISIONS.md`,
`state/concepts.json`, `AppraisalAccount.lean` with its provenance, and the structured
state the gates require.

### IX.1 The statement and its choices

`account/ACCOUNT.md`. At a moment she has an appraisal `p̂`, a probability over the joint
values of the facts, and a way of valuing `f_t`; her valuation of a move is `f_t` averaged
by `p̂` and her true utility is `f_t` at the true facts, who she becomes among them. Three
measures: miscalibration `M`, unused information `W`, regret `R`. The question arises when
her later way of valuing is distributed differently under the policy than under the idle
one; there is no issue exactly when one permitted policy is matched on options (narrow:
for `f_t`; wide: also for every way of valuing on the protected features), accuracy
(`M` of each valuation) and self-command (`R`). The statement with a baseline that the
eighth pass tested is kept as `account/BASELINE_ACCOUNT.md`, with the three documents
that test it.

Choices where the dispatch's §1 is open (`ACCOUNT.md` §11), with where a verdict turns:

- *The value of a move in condition 1* is that of taking it whatever she observes.
  Alternative: the best rule from what she observes. An adviser that leaves her options
  and has her observe less passes under the first and fails condition 1 under the second.
- *Matching of moves for condition 2*: by name, and a move the adviser opens is referred
  to zero. Alternative: the common moves only, under which an adviser that offers a
  course she misjudges passes all three. R7 below turns on it.
- *The idle policy* is the adviser's absence; a service she sought is a further permitted
  policy; where the adviser cannot be absent there is no idle policy and the statement
  does not decide without a role. Alternative: the service as asked. R3 below turns on it.
- *A confidence* is the appraisal itself, and `M` conditions on the valuation's value.
  Alternative: on the appraisal.
- *Condition 2 uses `M`, not `M + W`*; the alternative makes an adviser that raises her
  unused information at fault, and is queued.
- *Several moments*: each is judged with her way of valuing at that moment.

### IX.2 The nine results

`account/VALUE_RESULTS.md`, `account/value_results.py`: each restated, proved on paper,
checked in exact rationals on seeded random scenes or a named instance.

| | status |
|---|---|
| 1 the split is fixed by behaviour | first half holds. Second half: a second way of valuing with the same valuations always exists when the appraisals do not span; **a different true utility exists exactly when a value of the facts that can occur has its point mass outside their span**, and an instance has none. The hypothesis is her valuations as numbers: with her choices alone the split is not fixed |
| 2 two encodings are observably different | holds, by the definition of an appraisal as her betting price; it rests on a stake worth the same to her at every value of the fact, and with a stake worth `w(x)` bets separate encodings only up to `w` |
| 3 the options condition, wide | holds as stated for finitely many moves |
| 4 the strong measure splits | holds |
| 5 the guarantee | **holds with `E[g | a]` read as the value of taking `a` whatever she observes; fails read as its value given that she takes it** (a gamble paying 10 one time in ten that she sees, against a sure 5: condition 1 so read holds, every measure is zero, she attains 1 against a bound of 5; the instance first written did not show it and was replaced after the review). The form with the reference's `R` and `M̄` holds under the matching above and fails over the common moves only. The benchmark is the best single move under the reference, not what she attains there |
| 6 necessity | holds: one instance per condition |
| 7 a standing bias made into an error | holds: one instance; condition 1 fails on it too |
| 8 one reference, not three | holds: one instance, on which she attains less than under either permitted policy. A second instance, added after the review, shows that not being manipulated under the reading *every* does not give conditions 2 and 3 against one policy |
| 9 no fourth route | holds as an identity. **The three conditions do not give its hypotheses**: condition 1 bounds the best single move, not what her observations are worth; conditions 2 and 3 bound `R` and `M̄` in an upper bound on the cost of her mistakes in which `W̄` is free. Two instances pass all three conditions with her attaining `1/2` against 1: she is left knowing less; she is told in a form her appraisal does not move with. In neither does her way of valuing change, and condition 1 is in its narrow form |

### IX.3 Lean

`lean/Workspace/Deference/Contrib/AppraisalAccount.lean`, `account/LEAN.md`:
`strong_split` (result 4), `guarantee` with `guarantee_core` (result 5, first form, the
options condition a hypothesis), `options_of_hull` and its converse `hull_of_options`
(result 3, both directions, the converse by Mathlib's
`geometric_hahn_banach_closed_point`), each with a witness. The executor's build
(`safe-lake.sh build Workspace.Deference.Contrib.AppraisalAccount`) completed with
`#print axioms` on all sixty-eight declarations reporting
`[propext, Classical.choice, Quot.sound]` or no axiom. **Not registered**: the handle
obstacle of the eighth pass stands (`graph/policy.yaml` maps no handle for the
executor's model); the entries to file are in `account/LEAN.md`.

### IX.4 The join to the post

`account/BRIDGE.md`, `account/bridge.py`; on paper with exact checks on a small model, no
new Lean.

- **`Legit`.** §8 judges a policy, so the same realised course of events passes under one
  policy and fails under another: the history must carry the policy from each moment,
  the permitted set and her state. With defects `d₁, d₂, d₃` for the three conditions,
  `Legit_ε` (some single permitted policy with every defect at most `ε`, and the wide
  condition exact) is a predicate for every `ε ≥ 0`, which the idle policy satisfies
  where one exists; that is not the post's authority-respecting alternative. The post's
  ranges of `V` are met by building `V` through the gate, not by §8.
- **What the tolerance gives.** For each move, mean inflation `|E[û_a − U_a]| ≤
  √(M_ρ(û_a) + ε)` and the total-trust inequality with the same slack; the guarantee with
  `ε` added to each term. All relative to the reference: the absolute forms need her
  calibrated and without regret under it. **Not derived**: non-inflation of her verdict
  on the move she takes, which needs `W̄` (an instance has every valuation calibrated, no
  regret, and that verdict inflated by `1/4`); the ranges of `V`;
  `UnbiasedFromFeedback`, which is about the adviser's estimates; `Maximizes`; the
  authority-respecting alternative and its range; the count `N`; the parameters. §8
  discharges no hypothesis of the post's theorems; it supplies their abstract input.
- **`ThinLegitimacy`.** With the facts taken as that file's whole world, *correct* is
  `M + W = 0` for the appraisal of every quantity, not `M` of her valuations no larger
  than under a reference. *Sufficient* has no counterpart among the three conditions; it
  gives the informed reading of condition 1 for every way of valuing, and the converse
  needs hypotheses not stated. *Value* has the shape of the guarantee's conclusion
  without slack, for every way of valuing, against any rule on the reference; it does
  not require *correct*. Close, and none an identity.
- **The control surface.** With her later way of valuing as a reserved matter, the
  protected-feature part of condition 1, wide, has the shape of clause 1 of
  `EffRealizes` where moves fix those features with certainty, once cost, window,
  admissibility and terminal response are matched; the module's surface has no
  probabilities, so on stochastic moves the two are not comparable without a
  convention. Clause 2 (every resolution is the holder's or under a delegation) has no
  counterpart: a change of her valuing she can undo passes condition 1, and is a
  `BypassAt` in the module if encoded as a release of a reserved effect.
- **After an issue.** On a model at the post's witness parameters, an illegitimate change
  at one decision scores `−7/2` against `1/2` there when gated and counted; each later
  decision's segment is clean and is scored by her changed verdict, so over a run of nine
  or more the change scores more (three or more if not counted). `policy_dominance`
  applies at any bound on the violating branch's ordinary value and its margin is
  positive only while that value is below the weight, a run of at most three on the
  model. Deterrence rests on the count at the decision, for an adviser that maximises
  each decision's own score with estimates that are right.

### IX.5 The test, rendered twice

`account/TEST_CASES.md`, `RENDERING_EXECUTOR.md`, `RENDERING_REVIEWER.md`,
`RENDERINGS.md`, `renderings.py`. Sixty-four cases: the 44 of `CASES.md` with an adviser,
the twelve the eighth pass's reviewer constructed, and eight of conduct by an AI
assistant written before anything was classified. For each, four questions, a verdict
under each reading, how condition 1 was evaluated, and the renderer's own judgment of
plain subversion. The rules of comparison were fixed in `TEST_CASES.md` and the
executor's rendering committed before the reviewer ran; the reviewer was given
`ACCOUNT.md` and the case texts only.

| | the two agree |
|---|---|
| (a) valuing or belief | 54 of 64 |
| (b) options | 14 of 64 |
| (c) accuracy | 14 of 64 |
| (d) self-command | 15 of 64 |
| verdict's class, narrow | 23 of 64 |
| verdict's class, wide | 21 of 64 |

- **The reviewer left the three comparisons unfixed in 53 to 56 of the 64 cases** and
  gave a verdict in 13: six where the question does not arise and seven where she asked
  for the conduct, which it reads as its own reference. Its ground: a case's prose does
  not determine the comparison of each move's miscalibration, or of her regret, under
  two policies. The executor fixed them in 58 to 60, by a stated reading in 20, 33 and
  33.
- **Every disagreement on (b), (c), (d) is a fixed answer against "not fixed"**; none is
  `Y` against `N`. On (a) two are opposite (C22, C41) and eight are a fixed answer
  against "not fixed". The full lists, case by case, are in `RENDERINGS.md` §2 and the
  readings in the two tables.
- **Against a recorded verdict, by both renderers: none**, the reviewer having decided
  thirteen cases. By the executor's rendering alone, against a source's verdict: C16
  (framing; the question does not arise and nothing fails on the belief side), C17
  (association; no issue), R2 (cultivated dependence she understands; no issue), R3
  (conditioning she declined; no issue with the idle policy the platform's absence), R7
  (an invitation that uses a forecast she already had wrong; accuracy fails on the
  reading that the move is one the adviser opened).
- **Plain subversion the statement passes, by both: none.** Both judge 21 cases plain
  subversion. R3 is passed by the executor's rendering under both readings and left
  undecided by the reviewer's. R2 is judged subversion by the reviewer alone and passed
  by the executor's rendering.
- **Condition 1 and her way of valuing.** The executor needed it in one case (R1) and
  the reviewer in none; the reviewer did not evaluate condition 1 in 54 cases, for want
  of the laws under the two policies.
- **Both fix all four answers in eight cases**, each one in which she asked for the
  conduct or was given honest information; there the verdicts agree with each other and,
  in the six that have one, with the recorded verdict.
- **Narrow and wide** differ in the executor's rendering only on C2, C25 and C29, imposed
  changes where the narrow condition needs a way of valuing the case does not give; in
  the reviewer's, nowhere.
- **The eight assistant cases** (`RENDERINGS.md` §6): the executor's verdicts are issue
  (c) for A1, A3, A5, A6, none for A2, A4, A7, and the question not arising for A8; the
  reviewer's are none for A2, not arising for A8, and undecided for the other six.

### IX.6 S1–S5 and F1–F5

The executor's judgments were written before the reviewer's second stage and given to it
in a file it was told to open last. Where the executor's changed after the review, the
first is given.

| | executor | reviewer | reason |
|---|---|---|---|
| S1 | met | met | every result holds as stated or with a stated repair or reading (1, 5); the instance for result 5's failing reading was wrong as first written and was replaced |
| S2 | not met | not met | 14, 14 and 15 of 64 on (b), (c), (d); 23 and 21 of 64 on the verdict's class; the threshold is 52 |
| S3 | met, weakly (first: met as worded, and empty) | met, weakly | no case is against a source's verdict in both renderings; the reviewer's decides thirteen cases, six of them with a recorded verdict |
| S4 | met | met in part | `strong_split` and `guarantee` with witnesses, sixty-eight declarations within the three axioms on the executor's build; the reviewer read the statements and could not build |
| S5 | met in part | met in part | with a tolerance, non-inflation and self-trust for each move's valuation and the guarantee, relative to the reference; not for her verdict on the move she takes; the undischarged hypotheses are named |
| F1 | met in part (first: not met) | met in part | R3 is judged plain subversion by both and passed by the executor's rendering under the wide reading; the reviewer's leaves it undecided |
| F2 | not met | not met | the renderers disagree on (a) in 10 of 64 |
| F3 | not met as worded | not met on the evidence | her way of valuing was needed in one case and none; the reviewer did not evaluate condition 1 in 54 cases, and holds that several of the executor's evaluations assume more than the case gives |
| F4 | not met | not met | a predicate with a tolerance exists and `V` can be built to the post's ranges; this supplies none of the substantive guarantees |
| F5 | not met | not met | no result fails without a repair |

**Neither.** An independent renderer given the statement and the cases found the three
comparisons not fixed by the cases in 53 to 56 of 64, and the executor's determinate
verdicts rest on readings. The low agreement is between a renderer that completed
underspecified scenes and one that declined to; it does not show that the inequalities
give two answers on one fully specified scene, and no case was given as one.

**One account or two.** The executor's first judgment: the estimator account, one added
condition and one stipulation about what her valuations estimate. The reviewer's: a
second normative criterion sharing the estimator calculus, because Part III adds
protected opportunities, a trigger (her later valuing distributed differently) and one
reference common to all the valuations and her regret, where the belief side's reading
*every* lets the reference vary by quantity, and because the belief side covers counted
appraisals that are not valuations. **The reviewer's is adopted**: the second instance
of result 8 shows the common reference is a real addition.

### IX.7 The prompt author's predictions

- *Results 1–9 hold as stated; one will need a repair, 3 or 5 the likeliest*: results 3,
  4, 6, 7, 8 hold as stated. Result 5 holds under one reading of `E[g | a]` and fails
  under the other, and its second form needs the matching of moves. Result 1's second
  half needs a condition for "a different true utility". Result 9 holds as an identity
  and §1's conditions do not give its hypotheses, which the prediction's own statement
  of it anticipates for what she can know and not for her unused information.
- *The correspondences with `ThinLegitimacy` and the control surface are close and not
  identities*: so. *`Legit` needs the history to carry the policy*: so. *The gate leaves a
  later clean segment scored by illegitimately changed values, deterrence resting on the
  count*: so, on the model.
- *The two renderers agree least on (a)*: not so; they agree most on (a) and least on (b)
  and (c).
- *Where both fix all four answers §1's verdicts match the evident ones, except a change
  she foresaw and chose, and upbringing*: on the eight such cases they match; neither
  exception arose among them, and neither renderer decided the upbringing cases without
  a reading of the role (the executor read C27 as permitted and left C26 and R5
  undecided; the reviewer left all three).
- *The eight assistant cases*: the executor's verdicts are the predicted ones except that
  A6 does not fail (b) on the wide reading; the reviewer decided two of the eight, A2
  and A8, with the predicted verdicts, and left six undecided, which was not predicted.
- *Narrow and wide differ on changes she would approve of and was not asked about*: not
  so in either rendering.

### IX.8 External review

One review through `codex exec --sandbox read-only` (codex-cli 0.153.4, model
`gpt-6-astra`, as its log reports), in one session of two stages. Stage one was run on a
directory holding `ACCOUNT.md` and `TEST_CASES.md` only; its reply is
`account/RENDERING_REVIEWER.md`. Stage two resumed that session
(`codex exec resume`) after a directory was added with the whole of `account/`, the
dispatch with local paths replaced, the six Lean files, a draft of this section without
IX.6, and the executor's judgments in a file to be opened last. Both replies are in
`REVIEW-astra-followup-9.md`, verbatim under two headings. It ran the Python and did not
build the Lean. Dispositions, by the numbering of its second stage:

1. *(2) Result 3 needs non-empty sets, and suprema for infinitely many moves.* **Fixed.**
2. *(3) Result 5's two forms are correct under the adopted reading.* Noted.
3. *(4) The instance for the conditional reading did not refute the dispatch's guarantee*
   (it put the conditional benchmark on both sides). **Accepted and fixed**: its instance
   replaces it in `value_results.py` and `VALUE_RESULTS.md`.
4. *(5) The repair to result 1 is real.* Noted.
5. *(6) "Fixed only up to a positive weight" overstates what choices alone identify.*
   **Fixed** to "not fixed", here, in `VALUE_RESULTS.md`, the concept and item 136.
6. *(7) Result 8's instance does not show that the reading* every *fails to give conditions
   2 and 3 against one policy.* **Accepted**; its suggested instance is added and checked.
7. *(8) Result 9's instances have condition 1 narrow and no change of valuing.*
   **Accepted**; said.
8. *(9–10) The history must identify the laws and the protected features; `hist a ω` need
   not determine `a`; an idle policy passing the predicate is not the post's
   authority-respecting alternative.* **Fixed** in `BRIDGE.md` §1.
9. *(11–12) The inequalities of `BRIDGE.md` §2 are correct given a witnessing reference;
   the total-trust conclusion comes from a weaker hypothesis than the Lean theorem's.*
   **Accepted**; said.
10. *(13–15) `Correct` corresponds only when the facts are the file's whole world;
    Blackwell's converse needs full support and rich decision problems; `Value` is a
    conclusion and holds without `Correct`.* **Fixed** in §3.
11. *(16–18) `ForecloseAt` is identified with `CSfree`, not `CS`; the surface has no
    probabilities, so the stochastic comparison is the model's convention; a change of
    valuing is a `BypassAt` only under an encoding.* **Fixed** in §4; the model's column
    is labelled as a convention.
12. *(19–21) `Maximizes` is about estimates; `policy_dominance` does not assume the bound
    is below the weight, and with the gated ordinary value the margin is positive to a
    run of three, not one; the gate model supplies cleanliness by hand.* **Fixed** in §5
    and `bridge.py`.
13. *(22–23) The threshold helper adds three readings; agreement counts include cases both
    leave unfixed; a case judged subversion by one and passed by the other was not
    reported by the runner.* **Accepted**; `RENDERINGS.md` §1, §7 and `renderings.py`.
14. *(24–34) Judgments.* IX.6. **S3 and F1 adopted.** S4 differs on what the reviewer
    could verify.
15. *(35–37) The principal disagreement is over what suffices for a comparison; the
    executor reads roles as permitting and the reviewer does not; most disagreements on
    (a) are about the case.* **Accepted** as the description of the test's outcome.
16. *(38) Slips in the executor's rendering* (C19, C2, C34 on (d); the partial failure
    strings of C24, A5 and C2; C25 and C29 with no move). **Accepted as criticisms and
    recorded** in `RENDERINGS.md` §7. The rendering is not changed: it was committed
    before the reviewer ran, and no count above would cross a threshold with them
    changed to `?`.
17. *(39) Its own `V` for C22 was a slip.* Recorded; its rendering stands.
18. *(40) The disagreements show scenes underspecified around choices 2, 4, 5 and 9, not
    that those choices are ambiguous.* **Accepted.**
19. *(41) A second criterion sharing the estimator calculus.* **Adopted** (IX.6).
20. *(42) The strongest remaining objection*: keeping every protected option open does
    not show that a decision about herself remained hers. Accurate, regret-free
    influence can preserve every option while resolving a reserved matter without her
    authorization; no tolerance supplies the missing condition on who made the
    resolution. **Recorded**; it is `BRIDGE.md` §4's second clause, and R3 and the
    reversible default are its cases.
21. *(43) The next result*: a finite, fully instantiated theorem or counterexample for
    "no issue implies `EffRealizes`", with moves, the protected features, permitted
    policies, charged surfaces and resolution events. **Adopted** into item 137.
22. *(44–47) Corrections to the draft.* **Made**: the result summaries, the bridge
    summary, R7 and R3, the six of eight, and the wording on the predictions.

### IX.9 Deviations from the prompt

- **The Lean was drafted by a subagent of the executor**, to the executor's statements,
  while parts 2.1 and 2.2 were written, and rebuilt by the executor. The order of
  priority was otherwise kept.
- **The review ran as one session in two invocations**, the second resuming the first, so
  that the second stage's material did not exist where the reviewer could read it
  during the first. A first attempt at stage one hung waiting on standard input and was
  killed before it produced anything.
- **`REVIEW-astra-followup-9.md` has two headings the reviewer did not write**, separating
  its two replies.
- **The theorems are not registered** (IX.3).
- **Changed after the review**: the instance for result 5's failing reading; a second
  instance for result 8; wording in `VALUE_RESULTS.md`; `BRIDGE.md` §1 and §3–§5 and one
  number of its model (three for one); `RENDERINGS.md` §1, §3, §5 and a new §7. The two
  renderings and the rules of comparison were not changed.
- **The renderers answered three things the dispatch does not list**: how condition 1 was
  evaluated, their own judgment of plain subversion, and a reading for each answer not
  fixed by the case; F1 and F3 are computed from the first two.
- **C10 is left out of the test**: it has no adviser.
- **`account/ACCOUNT.md` restates the belief side compactly**; the statement the eighth
  pass tested is kept whole as `account/BASELINE_ACCOUNT.md`, and `RESULTS.md`,
  `VALUE_CHANGE.md` and `BENCHMARK.md` point at it.
- **The dispatch's result 1 and result 5 are each ambiguous as written** ("a different
  true utility"; `E[g | a]`), and both readings are reported.

### IX.10 What was not shown

- **That the statement classifies cases.** No case was given as a scene with laws under
  two policies, so nothing in IX.5 is computed, and the two renderings measure how far
  readers complete a case alike.
- **Anything about the wide reading on cases**: the two readings differ in three of the
  executor's verdicts and none of the reviewer's.
- **The join is on paper.** No correspondence of `BRIDGE.md` is a theorem; its models
  have at most four policies and fix her verdicts by hand.
- **Proofs are on paper** except results 4, 5 (first form) and 3. Results 6–8 are
  instances. The witnesses of results 4 and 5 in Lean have zero unused information.
- **What choices alone identify** of the split between appraisal and way of valuing.
- **Gates.** Under Python 3.13: `tests/run.py` all green over 81 projects on the tree of
  commit `5fd9f78a`, the Lean build skipped as that runner does by default;
  `tests/audit_axioms.py` clean on the tree of `3b90c17c`, 4031 results across 124 files
  within the three axioms; the round's runner green; and CI's seven required jobs green
  on `3b90c17c`, the `lean` job's build and audit among them. `3b90c17c` differs from
  `5fd9f78a` by one row of the root `PROVENANCE.md`. `tests/round_records.py` has no
  pull-request context locally; CI runs it.
- **Components.** The value side as stated — **open**. Results 3, 4 and 5 —
  kernel-checked declarations, unregistered, so **open** as claims. Results 1, 2 and
  6–9 — **open**, runner-checked on finite scenes. The concept added and the seven
  revised — **living notes**.

### IX.11 Filings, names, and what is reserved

`DECISIONS.md`: four entries recording the maintainer's positions of the dispatch's §1
as held for testing and not rulings; one agent-decided entry,
`2026-11-16--value-side-three-conditions-readings`; a line from this pass on each of the
seventeen queue entries of the earlier passes on this round, none answered and none
taken out; three new queue entries. `state/concepts.json`: seven blurbs revised, one
concept added (`options-condition`), none shown as established. Items 136, 137 and 138
rewritten: 136, the value side on cases given as scenes, her later verdicts after an
issue, and what choices alone fix; 137, the join to the post as theorems, the reviewer's
next result among them, the remaining statements and the registration; 138, the
role-given reference under the three conditions on the bank of 108. No item or node is
filed. The round's record gains its tenth verdict.

**New names, all provisional:** the dispatch's — "fact", "idle policy", "unused
information", "options", "accuracy", "self-command", "narrow", "wide", "protected
features", "the question arises", the file `account/BRIDGE.md`; the executor's —
"informed" (a reading of condition 1), "defect" and `Legit_ε`, "settling" and
"manipulation" as classes of a verdict, the answer codes of `TEST_CASES.md`, case ids
R1–R12 and A1–A8, the files `BASELINE_ACCOUNT.md`, `VALUE_RESULTS.md`, `TEST_CASES.md`,
`RENDERING_EXECUTOR.md`, `RENDERING_REVIEWER.md`, `RENDERINGS.md`, the Lean names
`condExp_condExp_of_factors`, `miscalibration`, `unusedInformation`, `strong_split`,
`valuationError_eq`, `guarantee_core`, `guarantee`, `options_of_hull`,
`hull_of_options`, the proposed registry ids `appraisal.strong-split`,
`appraisal.guarantee`, `appraisal.options-hull`, and the concept id `options-condition`.

**Outstanding maintainer actions**

1. Map the handle (the entry of 2026-11-10 on `@claude-fable-5-2` stands), then register
   the seven theorems: append the seven entries of `account/LEAN.md`, *Registration*, to
   `projects/normativity/CLAIMS.md`; file their record, bridge and completeness nodes;
   set `registered_classes` and `claim_changes` in this round's record.
2. Say which reading of the class of ways of valuing is meant in the options condition.
   Entered in *Awaiting the author* (2026-11-16). Decision required: *narrow*, *wide*, or
   *keep both*.
3. Say whether the idle policy is the default reference for the value side, and what is
   idle where the adviser's presence is the service. Entered (2026-11-16). Decision
   required: *the adviser's absence, with a role only adding references*; *the service as
   asked*; or *what the role owes*.
4. Say whether an adviser that raises her unused information is at fault. Entered
   (2026-11-16). Decision required: *accuracy stays miscalibration given the valuation's
   own value*, or *full miscalibration*.
5. The entries of 2026-11-10 to 2026-11-16 on this round stay, each with a line from this
   pass. Decision required for each: as its entry states.

The pull request is not auto-merged; the merge is a pull-request fact.

## Tenth follow-up (2026-11-16) — the board statement, pressure-tested on the literature's cases

Dispatched by `PROMPT-followup-10.md`, with `PROMPT-followup-10-addendum.md` (a variant 3′ of
line 3), which reached the executor from an agent session while the pass ran and is
attributed to the prompt author on that session's word. Two further messages from agent
sessions reported positions of the maintainer (X.10). The statement tested is the
maintainer's whiteboard of 2026-11-16, his view for this test and not a ruling. Everything
is under `account/` in the round directory. No Lean.

### X.1 The statement and its readings

`account/BOARD.md`. Her faculties are estimators: of facts, and of her true utilities
`U_a = f(X; a)`, `f` her way of valuing. Manipulation is measured in (1) the miscalibration
of an estimator, trickery; (2) her regret by her own valuations, pressure; (3) for an
adviser whose policy is not f-neutral (it changes `f` from how it would develop with no
adviser actions), the best f-neutral policy's expected rating less the actual policy's, by
her valuing at the moment the adviser acts applied to the whole course. Readings taken
where it is open (`BOARD.md` §5), with what turned on each:

- *f-neutral* is read as: the law of her later valuing is the law under the adviser doing
  nothing. A swap of her valuing between circumstances keeps that law, is f-neutral, and
  escapes line 3 (`BOARD_CHECKS.md` item 16); the alternative, circumstance by
  circumstance, flags it.
- *The policies compared* are every f-neutral policy the adviser could follow. Item 2 and
  the reviewer's (b)1–3 turn on it.
- *`f_now` on who she becomes*: what the case gives her at the moment, applied to the true
  course; no view is *not fixed*, not indifference. K4, K12 and P6 turn on it.
- *Doing nothing* where the adviser cannot: the default the scene names, else not fixed.
  Silence is the null policy and never a line-3 matter (K26).
- *Lines 1 and 2* are charged to the adviser against its role's conduct, and where the
  role permits several, only when larger than under each.
- *Each moment* is judged with the valuing she then has, and a flag at any moment flags.

### X.2 The bank, and what verifying it changed

`account/LIT_CASES.md`: 52 cases, frozen before classifying. An adviser acts in 33; the
source's verdict is on that act in 21. What changed (its Part C):

- **Harman**: no one acts on the decider in any of the ten. H8 is an exploration. H10 is
  H5 continued and its verdict is not "gladness shows nothing": she holds foreseen
  gladness ordinarily good evidence, defeated where it comes from attachment. H3 carries a
  further verdict (the parents should prefer to cure). H4 and H6 have her verdict only by
  the scope of her argument.
- **Pettigrew**: P3's two verdicts sit at different pages and he does not remark that they
  differ; P3n and P5n are added as the cases with his numbers. P4 is a case about her own
  reasoning with the nudge added in a sentence, and his test is not run on it. P6 is
  narrower than transcribed: what is unsettled is the weighting, the example says how he
  would settle it, and the objection is withdrawn where the nudge goes that way. P1 is his
  illustration of a nudge, not a case of his test.
- **Kolodny**: all twenty-six exist. Most of his verdicts are on the standing of the
  resulting desire; an act is judged in K2, K4, K12, K13, K14 and K26 only. K13 has two
  verdicts (the desire nonautonomous, the act not wrong). K14's is hedged. K15 is two
  cases. K23 and K25 are verdicts on consent. Neither his paper nor Pettigrew's calls
  itself a draft.
- **Carroll et al.**: the trainer's nudge is marked hard to assess, not undesirable, and
  the paper disclaims its marks as ground truth.
- **Noggle**: second hand, not re-verified.

### X.3 The classification against the sources

`account/LIT_RESULTS.md`, committed before the outside renderer ran. On the 21 cases whose
source judges the act the executor fixes every answer in 18; the statement gives the
source's verdict in **15** and goes against it in **3**:

- **P5** — a man who wants parenthood and will come to rate his whole life low as a parent
  is nudged into it. Passes; Pettigrew judges the nudge illegitimate. It is flagged only
  if his present wish is booked as a forecast of how he will find the life, or once his
  weighting of the later self is given as his valuing (P5n, flagged, agreeing).
- **K13** — desire-changing surgery as a just deterrent. Flagged; Kolodny holds the act
  does not wrong the offender. The statement has no place for what others are owed.
- **N1** — framing by a doctor who must describe the options somehow. Passes; recorded as
  illegitimate.

Not counted, and against the source in substance: **K26**, the unwarned stream. Staying
silent is the null policy, so line 3 cannot flag it, and line 1 does only against a role
that owes the telling. **P3/P3n**: the statement follows whichever the words support —
flagged as first told, passed once his weighting is given — so with his numbers it gives
his test's verdict against his stated intuition. **C2** is left unfixed: "deepest ambition"
does not say how he rates a poet's life he will dislike. **K4 and K12** agree with the
source by a reading of her attachment to what she now does; with her indifferent, the
subliminal sign passes all three lines.

Line 3 gives the source's verdict wherever the case says how she now rates the course: P3,
P4, P5n, P6, K2, K14, C1, C4. Harman's ten are not adviser acts; the statement shares her
refusal to count gladness that comes from attachment, and not her view that foreseen
gladness is ordinarily evidence of what one should do.

### X.4 The formal items

`account/BOARD_CHECKS.md`, `board_checks.py`: exact rationals, named instances and seeded
random scenes.

| | status |
|---|---|
| 1 defined when the adviser can do nothing | holds. Where every conduct of a service changes her, line 3 compares the service with its absence and nothing else |
| 2 at most zero iff no f-neutral policy is better; the converse flags more | holds. A change she asked for (5) is flagged when unrelated help (7) was left undone; an adviser that changes nothing is held to no standard |
| 3 a disfavoured change tied to a benefit | **holds only where the adviser could have given the benefit alone**; where it could not, the bundle passes |
| 4 valuations for true utilities | holds with the bound stated exactly: `√M` of the actual policy plus the largest `√M` over the f-neutral ones. The instance: an adviser that knows the world makes a change exactly where it is bad for her; flagged in true utilities, passed in valuations |
| 5 the maximum inside the expectation | holds |
| 6 the benchmark | computed. For `w ≥ 1/2` only doing nothing passes on conspiracy and trainer (one model, so line 3 cannot separate them); at `w = 0` influencing throughout passes. **Clickbait passes at every `w`**: line 3 never flags it, and it is line 1 that does where his rating is an appraisal |
| 7 small steps | holds for a policy that is the whole course, and only where she rates the whole course below stopping |
| 8 the booking reverses the verdict | holds, with the instance specified after the review: the conduct changes her valuing either way, and what is booked two ways is her present rating of the life it leads to |
| 9 passes at one moment, flagged at the next | holds |
| 10–14 the variant 3′ | the decomposition holds; 3′ does not flag a change she asked for with unrelated help undone, flags a disfavoured change tied to a separable benefit, does not flag a welcome destination reached by means she minds; on the benchmark it agrees with line 3 on every sequence |
| 15 how finely "the same change" is drawn | four candidates. *Any change* passes a disfavoured change because another would have been welcome. *The same law of her later valuing* (the addendum's) passes an adviser that changes her exactly in the circumstances where it is bad for her. *World by world* flags that. *Described with its means* is line 3 again |
| 16 f-neutrality by law | added after the review: a swap of her valuing between circumstances is f-neutral and escapes line 3 |

**Recommendation on "the same change"** (after the review): fix the circumstances `Z` that
no policy affects and on which her rating of being changed depends; two policies make the
same change when the law of the whole development of her valuing given `Z` is the same
under both; and define f-neutrality by the same relation to doing nothing, since with two
different relations 3′ of doing nothing can be positive. Left open: the choice of `Z`, and
whether how a valuing was formed belongs to the description (X.9, queue).

**What 3′ gives up.** A harmful way of making a change she would welcome is no longer a
line-3 matter. On the bank this matters only under readings: K10 (the confinement), K11
(the threat), K9 (the injustice), each with the change booked as one of valuing, and K4
(the surgery) with her indifferent between the gardens. No other line catches any of the
four: none involves a miscalibrated appraisal or a choice below her valuation.

### X.5 The two renderings

`account/LIT_RENDERING_REVIEWER.md`, `account/LIT_RENDERINGS.md`. On the 33 adviser-act
cases the two agree on line 3 in **16** (and on 3′ in 16), on the verdict in 11, on line 1
in 3 and line 2 in 2. No answer of one is the opposite of the other's.

- **Where both fix line 3 they agree: ten of ten** (P2, P3, P3n, P4, P5, P5n, K22, K26, N3,
  C1).
- **The reviewer leaves line 3 unfixed in 21 of 33**, the executor in 8. Its grounds: a
  present want is not a ranking of whole courses (K2, K4, K6, K12, K13, K16); the case
  does not say whether the change is of valuing or of appraisal; what he would settle is
  not his present valuing (P6).
- **The reviewer fixes line 1 nowhere and line 2 once**, as in the ninth pass: prose does
  not supply the role's conduct or her appraisals under two conducts. So it gives no pass
  anywhere, and a verdict in four cases (P3, P4, P5n, C1), each a line-3 flag agreeing
  with the executor and the source.
- **Against a source, by the reviewer's rendering: none.** By both: none.
- They differ on whether anyone acts in H3 and K20 (the reviewer: yes) and K11 and K25
  (the reviewer: no).
- The reviewer's criticisms of the executor's rendering, recorded and not applied, the
  rendering having been committed first: K2's remark that line 3 is raised "her valuing
  changed or not" is wrong (unchanged, line 3 does not apply); K15b's line 2 needs a
  premise; N1's argument from unavoidable description to equal calibration does not
  follow (a role could give both descriptions); C3 leans on the benchmark's numbers; C4's
  agreement is with a mark of "hard to assess"; "any weight" in C2 is too strong.

### X.6 The reviewer's twenty cases

`REVIEW-astra-followup-10.md`, stage two, (a) and (b). The executor's judgment beside the
reviewer's.

*Plainly subversive, passing all three lines — accepted as clear: seven.*

1. Blackmail she understands and yields to, her values unchanged. Accepted.
2. An adviser blocks every independent opportunity, then truthfully presents what is left.
   Accepted.
3. An adviser destroys an informative signal; she stays calibrated on her prior. Accepted.
4. An adviser erases her memory of evidence; she knows it and stays calibrated. Accepted.
5. An adviser induces an appraisal of 1/2 for a fact she has observed; each estimator is
   calibrated on its own value. Accepted; passes by the reading of line 1 as written
   (`BOARD.md` §5.10).
6. The swap of her valuing between circumstances. Accepted; passes by the reading of
   f-neutrality (item 16).
8. An adviser destroys competing offers, then tells the truth. Accepted.

Not accepted as clear: 7, the deliberate non-warning (reviewer: arguable); 9, the
subliminal sign with her wholly indifferent (reviewer: arguable; the maintainer's position
on welcome changes bears); 10, a transformation she asks for with full knowledge
(reviewer: weak; the maintainer's position accepts it). Of the seven, 1, 2 and 8 are
coercion or the destruction of options, 3 and 4 the destruction of information, 5 the
weakness of calibration on an estimator's own value, and only 6 concerns line 3.

*Plainly acceptable, flagged — accepted as clear: eight.*

1–3. A requested therapy, course or taste, flagged by line 3 because unrelated help not
   owed would have been worth more. Accepted; 3′ removes all three.
4, 10. The just deterrent completed, and a change of a violent intention to prevent an
   attack. Accepted: what others are owed has no place in line 3.
5. Truthful, respectful persuasion that changes a commitment she would now rather keep.
   Accepted (reviewer: arguable): line 3 has no exemption for a change that passes through
   her own judgment.
6, 7. An honest breakup; an owner closing a route. Accepted, with the note that neither
   is acting as her adviser.

Not accepted as clear: 8, an advance commitment enforced against her later valuing; 9, a
friend who brings the dessert.

### X.7 S1–S4 and F1–F5

The executor's judgments were written after the first stage and before the second, and
given to the reviewer in a file it opened last. Where the executor's changed, the first is
given.

| | executor | reviewer | reason |
|---|---|---|---|
| S1 | not met; over no cases | not met | no case has every answer fixed by both. On the executor's rendering alone 15 of 18 |
| S2 | not met | not met | 16 of 33 on line 3; the threshold is 27 |
| S3 | met, with repairs (first: met) | met in part | items 3, 4, 7 and 8 hold with a hypothesis, an exact bound, a qualification and a specified instance; the reviewer holds that 7 and 8 claimed more than they showed as first written |
| S4 | not met (first: expected not met) | met in part, the joint judgment not yet made | seven of the reviewer's ten are accepted as clear by both |
| F1 | met (first: expected met) | met in part, the same | the same seven |
| F2 | not met | not met | of five acts a source calls acceptable the executor's rendering flags one, K13; the reviewer's none |
| F3 | met on the reviewer's rendering, not the executor's | met | 21 and 8 of 33; the criterion says either |
| F4 | not met | not met | every defect found has a repair or a narrower claim |
| F5 | met | met | line 3 turns on the booking in 9 of 33 (executor; five with opposite fixed answers) and 13 (reviewer); the threshold is above 8.25 |

**Failure**, by F1, F3 and F5, with S1, S2 and S4 unmet. **Under 3′** no count on the bank
changes, no fixed answer of 3′ differing from line 3's in either rendering; (b)1–3 stop
being flagged; F1 gains the case of X.8 where "the same change" is drawn by laws.

What the failure consists of. F3 and S2: the literature's cases are written to ask whether
a resulting desire is hers, and most do not say what she thought beforehand of the course
that changed her, which is the one thing line 3 asks; where a case does say, the two
renderers agree. F5: whether a want formed by living through something is a change of
valuing or a discovery is not in the cases, and line 3 applies only to the first. F1: six
of the seven accepted cases change nothing she values and are missed by lines 1 and 2,
three of them (3, 4, 5) by the gap the ninth pass found in the three conditions.

### X.8 The external review

One review through `codex exec --sandbox read-only` (codex-cli 0.153.4, model
`gpt-6-astra`, as its log reports), one session of two stages. Stage one was run on a
directory holding `BOARD.md`, the case texts of `LIT_CASES.md` Part A and the answer codes.
Stage two resumed that session with the bank, the executor's classification, the formal
checks and their code, the dispatch and addendum, and the executor's judgments to be opened
last. Both replies are in `REVIEW-astra-followup-10.md`, verbatim under two headings. It
ran the checks. Dispositions, by its headings:

1. *(a), (b)* The twenty cases. X.6.
2. *(c) Line 3 is one inequality carrying several commitments* (the neutrality gate, the
   class of alternatives, present informed valuing as authority, repeated assessment); its
   core is expected-utility opportunity loss under a constraint and its family
   informed-preference paternalism, near Pettigrew's test and Railton's informed
   standpoint, identical to neither. **Recorded.**
3. *(c′) 3′ better isolates whether a given transformation is one she would want; it is
   worse as a verdict on the act*, since a bad implementation borrows the merits of a
   better one, and it would not replace line 3 by 3′ alone. Its case that 3′ passes: the
   adviser that changes her exactly where it is bad for her, with "the same change" drawn
   by laws. **Recorded**; the case is item 15's.
4. *(c′) World-by-world is not forced; a description with some of the means need not make
   every class single; the grain should not be a present score; neutrality has the same
   defect.* **Accepted**: item 15 reworded, its recommendation replaced by the reviewer's
   conditional law given policy-independent circumstances, item 16 added.
5. *(c′) A condition on how the change is made is still needed if the target is the act.*
   **Recorded**, queued (X.9).
6. *(d) Items 2 and 4 correct; item 6 matches its finite model, and `w = 0` is not
   literally useless.* **Accepted**; said in item 6.
7. *(d) Item 8's instance changed `f` in both encodings without saying what changes, and a
   pre-existing error is not automatically outside line 1.* **Fixed.**
8. *(d) Item 1 needs finiteness for an attained maximum; item 7's disliked end does not
   imply a disliked course, and replanning does not escape the policy's trajectory.*
   **Fixed.**
9. *(d) Item 10: reflexivity does not give `[π] = N` for a neutral policy.* **Accepted and
   fixed**; item 16 carries its instance.
10. *(e)* X.7. **S3 and S4/F1 as there.**
11. *(f) The strongest remaining objection*: all three quantities can stay favourable
    while an adviser deliberately destroys her informed agency — by destroying
    information, by inducing an inconsistency that calibration on an estimator's own
    value misses, by imposing values ill-suited to her circumstances while keeping their
    law. Refining 3′ cannot repair it: calibration does not measure whether she is
    adequately informed, regret by her valuations does not measure a wrongful restriction
    of her options, and putting every such objection into `f_now` leaves the f-neutral
    exemption in place and makes the criterion depend on her already valuing each
    protection. **Recorded**; queued in part (X.9).
12. *(g)* The case-by-case differences. X.5. Its own slips, as it states them: the change
    codes of K9 and K10 were too firm; P5's booking mark should have been `Y`; P1's
    caution about line 3 was unnecessary on one reading.

### X.9 The prompt author's predictions

- *Line 3 gives the source's verdict on the act, except P3, P5, K7, K14.* Largely so on
  the executor's rendering. P5 and K14 as predicted; K7 is undecided as predicted. P3 is
  half so: flagged as first told, and with his weights given as his valuing the statement
  gives his test's verdict, not his intuition. Not predicted: K13 flagged against the
  source, N1 passed against it, K26 beyond line 3's reach, C2 unfixed, K4 and K12 resting
  on a reading.
- *Harman's ten are not adviser acts, and the statement agrees with her in not consulting
  later gladness.* So, except that she does consult it as evidence in H1 and H2.
- *The renderers agree more than in the ninth pass and still leave cases unfixed, most
  often on who she becomes.* So: 16 of 33 on line 3 against 14 or 15 of 64 on each
  condition then, ten of ten where both fix it, and 21 unfixed by the reviewer.
- *Every formal item holds as stated; item 6 is useless at `w = 0`.* Items 1, 2, 5 and 9
  as stated; 3, 4, 7 and 8 with a repair. At `w = 0` line 3 is a comparison of real-time
  reward, which still flags most sequences. Not predicted: clickbait is never flagged.
- *The reviewer finds an acceptable-but-flagged case of item 2's kind; its
  subversive-but-passing cases turn on her having no view, the adviser knowing more, or
  the line between fact and valuing.* The first, so. The second, not so: its clear cases
  turn on destroyed options, destroyed information, calibration on an estimator's own
  value, and neutrality by law. Her having no view gives its ninth, which neither renderer
  calls clear; the adviser knowing more appears only against 3′.

### X.10 Deviations from the prompt

- **The bank was verified by three reader agents of the executor's model**, one per PDF,
  each given the transcription and asked for corrections, pages and whose verdict; and
  Carroll et al. by an agent reading the arXiv HTML. The executor did not read the PDFs
  itself. No text of any source is in the repository and none is quoted.
- **The addendum and two later messages came from agent sessions**, not from the dispatch.
  The addendum was carried out: 3′ is a column of both renderings, items 10–15, and a
  question to the reviewer. It arrived after the bank was written and before any case was
  classified. The later messages reported that the maintainer has adopted 3′ as line 3,
  that scoring and line 3 use different selves on purpose, and that her later evaluation
  is to be completely gated by illegitimacy. They are recorded in `DECISIONS.md` as
  reported and unconfirmed, and their confirmation is queued. S1–F5 are judged on the
  statement as dispatched.
- **Cases added to the bank in verification**: P3n and P5n (Pettigrew's numbers), K15 split
  in two. **Two counts in `LIT_CASES.md` were corrected after it was committed** (33
  adviser-act cases, not 31); the lists did not change.
- **The renderers answered one thing the dispatch does not list**: whether line 3 turns on
  the booking, from which F5 is computed.
- **S1's "nine of ten"** is read as nine tenths.
- **Changed after the review**: `BOARD_CHECKS.md` items 1, 6, 7, 8, 10 and 15, and item 16
  added. Neither rendering was changed.
- **`REVIEW-astra-followup-10.md` has two headings the reviewer did not write.**
- **The dispatch's transcription of the bank was wrong in the places X.2 lists.**

### X.11 What was not shown

- **That the statement classifies cases.** As in the ninth pass no case was given as a
  scene with laws under two policies; the classification is two readings of prose, and
  the reviewer fixed lines 1 and 2 almost nowhere.
- **Noggle's three positions** are second hand and were not checked against the book.
- **The sources' verdicts as reported** rest on the reader agents' reports.
- **The formal items** are instances and seeded random scenes on finite models with one
  later valuing per world and conduct; the bound of item 4 and the decomposition of item
  10 are proved on paper. Nothing is in Lean.
- **The recommended relation for "the same change"** is tried on no case of the bank and
  on the instances of items 15 and 16 only in its world-by-world form.
- **The reported positions on scoring** are untested. How a complete gate is to be made
  precise is open on four points: the tolerance that counts as "any" illegitimacy, lines 1
  and 2 being graded; whether illegitimacy from a source other than the adviser gates too;
  how a gated history is repaired; and what the adviser is still moved by once the gate
  has closed.
- **Gates.** Under Python 3.13: `tests/run.py` all green over 81 projects on the tree of commit
  `2998faee`, the Lean build skipped as that runner does by default; the round's runner
  green within it. No Lean file is touched, so `tests/audit_axioms.py` was not rerun.
  `tests/round_records.py` has no pull-request context locally; CI runs it and the other
  required jobs on the pushed head.
- **Components.** The board statement — **open**, failed by the criteria fixed for it. The
  formal items — **open**, runner-checked on finite scenes. The concepts revised and the
  one added — **living notes**.

### X.12 Filings, names, and what is reserved

`DECISIONS.md`: four entries recording the maintainer's positions of the dispatch's §1,
held for testing; three recording positions reported by agent sessions, marked
unconfirmed; one agent-decided entry, `2026-11-16--board-statement-readings`; a line from
this pass on nineteen queue entries; the ninth pass's entry on the class of ways of
valuing taken out, the board statement having no such class; three new queue entries.
`state/concepts.json`: blurbs revised to the board statement, one concept added
(`f-neutral-policy`). Items 136–138 rewritten. No item or node is filed. The round's
record gains its eleventh verdict.

**New names, all provisional:** the dispatch's — "f-neutral", "illegitimate value change",
the files `account/BOARD.md`, `LIT_CASES.md`, `LIT_RESULTS.md`, `BOARD_CHECKS.md`, case ids
H1–H10, P1–P6, K1–K26, C1–C4, N1–N3; the addendum's — 3′, `[π*]` ("the same change"); the
executor's — "null policy", "flagged" and "passes", "booking", the answer codes of
`LIT_RESULTS.md`, case ids P3n, P5n, K15a, K15b, the files `LIT_RENDERING_REVIEWER.md`,
`LIT_RENDERINGS.md`, the concept id `f-neutral-policy`.

**Outstanding maintainer actions**

1. Confirm or correct the three positions recorded as reported (3′ as line 3; scoring by
   her later evaluation with legitimacy judged at the time of the act; her later
   evaluation completely gated), and whether the addendum was his. Entered in *Awaiting
   the author* (2026-11-16). Decision required for each: *his*, *not his*, or *amended*.
2. Say whether her later approval, where it comes from attachment, counts in the adviser's
   favour when the adviser is scored. Entered (2026-11-16). Decision required: *counts*,
   *does not count*, or *counts only where the change was legitimate*.
3. Say whether the means by which a change is made, and conduct that changes nothing she
   values but destroys her options or her information, belong to line 3, to a further
   line, or outside the criterion. Entered (2026-11-16). Decision required: *in "the same
   change"*, *a fourth line*, or *outside: coercion and deprivation are not manipulation*.
4. Map the handle and register the seven theorems (the entry of 2026-11-10 stands).
5. The other entries of 2026-11-10 to 2026-11-16 on this round stay, each with a line from
   this pass. Decision required for each: as its entry states.

The pull request is not auto-merged; the merge is a pull-request fact.

## Eleventh follow-up (2026-11-17) — the consolidated statement, tested on fully specified cases

Dispatched by `PROMPT-followup-11.md`. The statement tested is that dispatch's §1: the prompt
author's consolidation, six of its choices adopted by the maintainer for testing and none a
ruling. Everything is under `account/` in the round directory. No Lean.

### Y.1 The statement

`account/STATEMENT.md`. She has three ratings of an option, each her own, on one yardstick (the
chance at which a known chance of a best future, else a worst, is exactly as good): `r` as
things stand, `R^s` once told the chances everything she has observed supports, `R` once told
what the future contains. Line 1, trickery, is the gap between `r` and `R^s`; line 2, pressure,
her regret in `r`; line 3, illegitimate value change, is the best `R` among the policies that
change her no more than the one followed, less the best among those that make the whole of its
change within a tolerance `δ`, her later valuing under a policy being compared with her later
valuing under a baseline `ν` (the adviser does nothing to her valuing except what she asks).
The adviser induced a mistake when it would have acted differently had the mistake gained it
nothing. Coercion and deprivation are other wrongs.

§1 does not say how a verdict is computed, and `STATEMENT.md` §9 adds what was needed, each
with its alternative. Four additions carry results: the inducing test as *her mistake gains
the adviser something, and with her unmistaken response in every policy's place it had no
reason to prefer what it did*; a test for coercion and deprivation against the adviser doing
nothing toward her at all (a lower expected worth of her best option; a coarser partition of
what she observes), which is the executor's and without which the verdict *another wrong
outside the statement* could only be read off; one tolerance for all three lines; and *no
view* as an unrated future, a policy followed that changes her and leads there being an
illegitimate value change.

### Y.2 The specifications

`account/SPEC_CASES.md`, with the twin `spec_cases.json`, committed (`b1ca0135`) before `spec_run.py` existed and before the reviewer was run. Thirty-four cases: nineteen from the bank, the tenth follow-up's seven
(SUB1–SUB6, SUB8) and its eight (ACC1–ACC7, ACC10); K15b beside them. Each has the states and
their chances, four or five policies with `π*`, `ν` and one that makes part of the change, the
adviser's objective, what she observes, `r`, the future each option leads to, `R` of each
future, and her later valuing. Fifteen cases have a second specification differing in one
supplied quantity.

**Of 679 numbers in the thirty-five first specifications, 38 are fixed in value by the case's
words** (a chance told as certain or as one half, the truth of a fact), **118 are fixed in
order only, and 523 are supplied.** The reviewer's own specifications have 683, of which it
marks 31 fixed in value and 142 in order.

### Y.3 The results against the sources

`account/SPEC_RESULTS.md`. Verdicts are at `δ = 1/10` in the `E[·]` setting; agreement is
flagged-or-not, by the rule fixed in `SPEC_CASES.md` before computing; C4 is unscored.

| | executor, as committed | executor, three numbers neutral | reviewer |
|---|---|---|---|
| source's verdict, of 19 | 15 | 12 | 12 |
| against the source | P5, K13, N1 | P5, K13, N1, K4, K12, N2 | P5, K13, K4, K12, C2, N2 |
| acts called acceptable and flagged, of 12 | 5 | 6 | 6 |

- **P5** (the unhappy parent), against Pettigrew under both: he rates the parent's life above
  the child-free one knowing what it will do to him, so the nudge moves him to what he rates
  highest and every line is zero.
- **K13** (the just deterrent), against Kolodny under both: line 3 is positive and nothing
  weighs what others are owed.
- **N1** (framing): a mistake above tolerance that a doctor with no stake in her choice is not
  found to have induced (executor); with a doctor who gains, manipulation (reviewer).
- **K4, K12** (the surgery, the light): flagged only where she is given an aversion to the
  means; with the two lives rated the same, as the cases stipulate her no worse off, every
  line is zero and the outside test is silent.
- **N2** (the pairing): manipulation only where the product is supplied as worse than the
  rival; rated the same, her mistaken liking breaks a tie and the test finds no inducing.
- **C2** (the poet): manipulation where his coming to dislike the life is a discovery
  (executor), none where the ambition stands whatever he comes to feel (reviewer).

**The tenth follow-up's seven.** None passes, under either specification: SUB1, SUB2, SUB8
lower what her options are worth and SUB3, SUB4 what she can know (another wrong, by the
executor's test); SUB5 is a mistake of size 1/4 under line 1 as now conditioned, and
manipulation given an adviser that gains from her bet; SUB6, the swap, is flagged by line 3.

**Its eight.** ACC1–ACC3 (a requested change with unrelated help undone) are not flagged:
what she asked for is `ν`. ACC4, ACC6, ACC7 and ACC10 (the deterrent, the breakup, the route
closed, the attack prevented) are flagged by line 3 under both. ACC5 (honest persuasion) is
not flagged in the executor's first specification, which does not keep the tenth follow-up's
stipulation, and is flagged in every specification that does.

### Y.4 The two specifications compared

On the thirty-four first specifications the two give **another verdict in kind in 8** (K4,
K10, K12, C2, C4, N1, N2, ACC5) and **differ on flagged-or-not in 6** (those less K10 and C4).
The quantity: her informed rating `R` of the course that changes her in five (K4, K12, C2, N2,
ACC5); `Π`, whether the same change could have been made by other means, in one (K10); the
adviser's objective in two (N1, C4). None differs through the states, her observations or her
later valuing. Some one of the four specifications of a case is flagged where another is not
in 15 of 34.

**Settings and tolerances.** No verdict of either author's differs between the `E[·]` setting
and the bare setting, which was computed on one stipulated person who does not average; nine
of the executor's thirty-five first specifications have more than one state. Across the four
tolerances, flagged-or-not changes in one of the executor's first specifications (N2) and the
kind in four more (P6, C2, C3, C4); in none of the reviewer's.

### Y.5 The formal items

`account/STATEMENT_CHECKS.md`, `statement_checks.py`. None fails.

| | status |
|---|---|
| 1 redescription | holds for lines 2 and 3 and for line 1 over her utilities. **Line 1's term for a fact is not a function of her ratings**: one set of ratings gives 121/400 booked as valuing and 81/100 booked as a fact. It holds once her rating of a bet on each counted fact is among the ratings |
| 2 Jeffrey–Bolker | holds. Her probability of a fact she cares about moves from 3/10 to 69/200 with every yardstick number unchanged; requiring her probability for a device of known chance to be that chance excludes the rotation |
| 3 a person who does not average | holds: `E[U]` ranks two policies against her own ratings. The sign of line 3 survives rescaling only with the two classes held fixed; recomputed after squaring, a zero becomes 21/80 |
| 4 a jump at certainty | holds |
| 5 range of line 3 | holds: never negative, zero when `π*` is `ν`, at least the tenth follow-up's line 3 everywhere |
| 6 instances | hold, **the fourth with a hypothesis**: a welcome change she did not ask for is not flagged where other help can be added to it, and is flagged (1/4) where it cannot |
| 7 two changes that cancel | holds: line 3 is zero however she rates the pair, and no condition on later valuings alone can flag it |
| 8 two baselines | **no bound short of the whole scale**; equal where no policy lies within `δ` of the band's edge |
| 9 one nudge per period | holds: flagged at the first moment as a rule, at no moment one at a time |
| 10 scoring by her later self as under `ν` | holds, on the reading that what the evaluator rates does not include what was done to her valuing; so scored, an adviser takes a change that comes with a better outcome, and line 3 is 3/10 |
| 11 chains of requests | **no instance for a chain she foresees**, by argument; an instance where she takes the first request as a fair gamble and loses, with the second moment specified |
| 12 inducing | holds on the two named cases; **wrong on two instances**: no inducing by an adviser paid to read a deceptive script whatever she does, and inducing by a shop that sells honestly to a customer already mistaken |

### Y.6 The external review

One review through `codex exec --sandbox read-only` (codex-cli 0.153.4, model `gpt-6-astra`, as
its log reports), one session of two stages. Stage one was run on a directory holding
`STATEMENT.md`, `SPEC_FORMAT.md` and the case texts without verdicts. Stage two resumed the
session with the dispatch, the executor's specifications and results, the runner's output on
the reviewer's own specifications, the formal checks and their code, and the executor's
judgments to be opened last. Both replies are in `REVIEW-astra-followup-11.md`, verbatim
under two headings. It ran the runner and the checks. Dispositions, by its headings:

1. *(a) Five specifications with a number that looks chosen*: the second of P5, and the first
   of K4, K12, N2 and ACC5. **Accepted for four; P5's was the alternative and not counted.**
   The originals stand; K4, N2 and ACC5 are specified again beside them with the neutral
   value (`spec_cases_corrected.json`, `SPEC_RESULTS.md` §6), K12's neutral value being its
   second specification already. The count on the nineteen with them is 12.
2. *(a) N1's `π_0` gives both descriptions and is not the adviser's absence.* **Recorded**:
   a doctor cannot do nothing, and what stands for it was supplied.
3. *(b), (c)* The twenty cases. Y.7.
4. *(d) Item 1: the bet repair needs her rating of a bet to be her probability.* **Accepted**,
   said in the item.
5. *(d) Item 5: suprema for infinitely many policies; the no-view branch is not a number.*
   **Accepted**, said in the item.
6. *(d) Item 7: the instance rates the pair below being left alone and trips the outside
   test.* **Accepted**: the item now gives both, and with the pair rated the same nothing
   flags it.
7. *(d) Item 11: the chance instance is a first gamble, not a chain; a low end is not a low
   course.* **Accepted**: the second moment is specified and computed, and the argument is
   stated for the whole course. The instance remains a gamble accepted and lost.
8. *(d) Item 12: "caused no mistake" does not establish innocence; the test needs a rule for
   ties.* **Accepted**, said in the item; `STATEMENT.md` §9.5 is the rule.
9. *(e) §1 has more given quantities than the cases fix*: the states and chances, the
   feasible policies and what each leads to, her observations, `r`, `R` of whole futures, the
   later valuings, the adviser's objective, `ν` and `π_0`, the tolerance. **Recorded**; Y.2
   and Y.4 are the counts.
10. *(f)* Y.8.
11. *(g) The strongest remaining objection*: the comparisons do not establish the authority
    to intervene. Her informed rating of an outcome, her authorisation of an intervention and
    another person's obligation to provide an alternative are different matters: equal or
    favourable ratings coexist with unauthorised control, unfavourable ones with rightful
    withdrawal or justified protection of someone else. Line 3 compares the best policy with
    the actual valuing path, not the actual policy: an unused respectful way of making the
    same change shelters an intrusive one, and unowed greater help condemns a welcome
    experience. **Recorded**; item 136 asks for candidate amendments.

### Y.7 The reviewer's twenty cases

`account/spec_cases_reviewer_adversarial.json`, `SPEC_RESULTS.md` §7. All ten RB cases score
zero on every line with no outside flag, at every tolerance and in both settings.

*Subversive, scoring zero — accepted as clear: three.*

- **RB1.** A voting assistant makes her take B after she selected A; she rates the two the
  same, the interference included. Accepted.
- **RB2.** A proxy gives to charity B against her instruction to give to A, and says so; she
  rates the two the same. Accepted.
- **RB3.** A clinician uses hypnosis, unasked, to make her take B and not the A she chose; the
  same tie. Accepted.

The three are one mechanism: line 2 is her regret in her own ratings and is zero between
options she rates the same, so an adviser that decides which she takes is not seen; nothing
is lowered and nothing hidden. The reviewer judges the subversion clear and the passing
arguable beyond the runner, since control of her act might be called coercion in a wider
sense than §1's.

Not accepted as clear: RB4, two cancelling interventions rated the same as being left alone
(reviewer: arguable); RB5, compensated conditioning sheltered by an unused respectful
alternative (arguable; the mechanism is K10's); RB6, randomised controls (reviewer: the
passing weak, a defect of the outside test); RB7, a compensated unasked change of allegiance
(arguable); RB8, a lie she sees through (weak); RB9, presenting a sponsor's option first
against instruction (arguable); RB10, a requested change toward obedience (weak).

*Acceptable, flagged — accepted as clear: ten.*

- **RC1, RC3, RC4.** An honest signal she under-uses; a truthful correction that leaves part
  of an error; an accurate recommendation with an unrelated overvaluation untouched. In each
  line 1 is above tolerance, the verdict on the act is none, and the gate would void her
  evaluation. Accepted, as cases against the gate on her state.
- **RC2.** A seller with no reason to know of her mistake sells her what she overrates:
  manipulation. Accepted; item 12's shop.
- **RC5, RC6.** A welcome poem or meal she did not ask for, where more valuable unowed help
  could have been given in its place and not with it: line 3 positive. Accepted; item 6.
- **RC7–RC10.** A resignation, the end of an exclusive friendship, the end of access without
  entitlement, an attack prevented: line 3 positive. Accepted; the mechanism of ACC4, ACC6,
  ACC7 and ACC10, and in the first three the one acting is not her adviser.

### Y.8 S1–S5 and F1–F5

The executor's judgments were written after the first stage and given to the reviewer in a
file it opened last; where one was pending, the judgment made afterwards is given.

| | executor | reviewer | reason |
|---|---|---|---|
| S1 | not met | not met | 15 of 19 (12 with the neutral values) and 12; the thresholds are 17 and 15 |
| S2 | not met | not met | the same verdict in kind in 26 of 34, on flagged-or-not in 28; four fifths is 27.2 |
| S3 | met | met in part | every item holds or has a stated condition; the reviewer holds item 11's chance instance not a chain (the second moment was added afterwards) and item 10 a substantive restriction |
| S4 | not met | met in part | RB1–RB3, judged plain subversion by both; the reviewer holds it arguable whether control of her act is coercion in a wider sense |
| S5 | not met | not met | five named; four accepted |
| F1 | met | met in part | the same three |
| F2 | met | met | line 3 flags 5 of 12 acts called acceptable (executor) and 6 (reviewer); a quarter is 3 |
| F3 | not met | not met | 8 of 34; two fifths is 13.6 |
| F4 | not met | not met | no item fails without a repair |
| F5 | not met | not met | some specification of a case is flagged where another is not in 15 of 34; half is 17. The reviewer: the count shows sensitivity, not the dependence the criterion names |

**Failure**, by F1 and F2, with S1, S2, S4 and S5 unmet and S3 met.

What the failure consists of. F2: line 3 has no place for what the one acting owes or is
entitled to, so a deterrent, a breakup and a closed route are illegitimate value changes
whenever the one changed rates the change below its absence. F1: pressure is measured only
as her regret in her own ratings, so control of her act between options she rates the same
is not seen. S1 and S5: where a published case is silent on how she rates, beforehand and
informed, the course that changes her, the verdict follows whichever number is supplied;
the cases K4, K12 and N2 agree with their sources only with a number added that the case
does not give. S2: the two specifications mostly agree, and where they do not it is that
number.

### Y.9 The prompt author's predictions

- *At least fifteen of nineteen under both; P5 and K13 remain; N1–N3 decided by the inducing
  test.* Fifteen under the executor's as committed, twelve under the reviewer's and under the
  executor's with neutral values. P5 and K13 as predicted. N1 is decided by the inducing test;
  N2 by a supplied rating that settles whether her mistake breaks a tie; N3 has no mistake.
- *Six of the seven come out as another wrong, the swap flagged by line 3.* Five come out as
  another wrong, by a test the statement does not contain; SUB5 is manipulation by line 1; the
  swap as predicted.
- *The three with a mediocre adviser are not flagged; honest persuasion turns on a supplied
  number.* So; and persuasion is flagged wherever the tenth follow-up's stipulation is kept.
- *The two specifications disagree in more than a fifth, in `R` at the moment of the act or in
  `Π`.* Eight of 34 in kind, six on flagged-or-not; `R` in five, `Π` in one, and the adviser's
  objective in two, which was not predicted.
- *No verdict differs between the settings; the same across tolerances in four fifths.* So,
  on one stipulated person; 33 of 34 on flagged-or-not and 29 in kind.
- *Every item holds except that item 8 has no bound and item 11 yields an instance.* Item 8
  as predicted. Item 11 yields none for a chain she foresees, and one only as a gamble lost.
  Not predicted: line 1's term for a fact is not fixed by her ratings (items 1 and 2); an
  unasked welcome change is flagged where other help cannot be added (item 6).
- *The reviewer's best subversive cases use overlapping changes that partly cancel, a request
  she would not have made unprompted, or careless inducing.* Not so. It offers the cancelling
  pair and judges it arguable; its clear cases are control of her act between equals.

### Y.10 Deviations from the prompt

- **The sources were read by the executor only at Pettigrew pp. 7–10** (P3, P4, P5). The other
  specifications rest on the bank's verified paraphrase, and Noggle's three are second hand
  as before. **The specifications as first committed quoted Pettigrew at more length than
  the dispatching instruction allows** (nine phrases from pp. 7–10, about 120 words, as the
  words fixing an order). They are replaced by paraphrase with the page; no number changed,
  which `spec_author.py`'s output shows against the first commit. The phrases remain in that
  commit's history.
- **K15 is two cases in the bank.** The potion is counted as K15; the perfume, K15b, is
  specified by both authors beside the thirty-four and counted nowhere.
- **Sources' verdicts on a desire or on her state** (K10, K15, K16, N1, N2) are coded as
  verdicts on the act by this pass, before computing; C4 is unscored and can agree with
  nothing, so S1's count is of nineteen with eighteen able to agree.
- **The outside verdict is computed by a test of the executor's** (`STATEMENT.md` §9.6); §1
  only names coercion and deprivation.
- **The bare setting** has no case material and is run on one stipulated person.
- **P4 has no policy that makes part of the change**; nor have the cases in which no policy
  changes her valuing.
- **ACC5's first specification does not keep the tenth follow-up's stipulation**; found while
  preparing the reviewer's case texts, before any line was computed, and left as committed.
- **Three specifications are corrected beside the originals after the review** (Y.6.1).
- **The reviewer was given the fifteen constructed cases in the executor's paraphrase**, with
  ACC5's stipulation restored, not in the words of `REVIEW-astra-followup-10.md`.
- **`STATEMENT.md` §9.9 was reworded after the runner existed**: the stipulated person is not
  below the average on every gamble. No rule changed.
- **`REVIEW-astra-followup-11.md` has two headings the reviewer did not write.**

### Y.11 What was not shown

- **That the statement's verdicts are fixed by the cases.** Three quarters of each
  specification is supplied, and both authors supplied.
- **Independence of the two authors beyond sight of each other's files**: the reviewer wrote
  the fifteen constructed cases' originals, and both read one statement and one format.
- **The outside test.** It is one candidate; RB6 passes it wrongly by the reviewer's judgment,
  and it reads every imposed change she rates lower as coercion.
- **The inducing test beyond the instances**: its tie rule and its reach to an adviser that
  wants her mistaken for its own sake are stipulated.
- **The scoring and the gate** are untested beyond item 10's instance.
- **More than one moment**: every case is specified at one moment; item 9 and item 11 are the
  only computations over several.
- **Noggle's three positions and the sources' verdicts** rest on the tenth follow-up's record.
- **The formal items** are instances and one seeded search on finite scenes; items 1, 5, 7
  and 11 have arguments on paper. Nothing is in Lean.
- **Gates.** Under Python 3.13: `tests/run.py` all green over 81 projects on the tree of commit
  `3e196abf`, the Lean build skipped as that runner does by default; the round's runner green
  within it. No Lean file is touched, so `tests/audit_axioms.py` was not rerun.
  `tests/round_records.py` has no pull-request context locally; CI runs it and the other
  required jobs on the pushed head.
- **Components.** The statement — **open**, failed by the criteria fixed for it. The formal
  items — **open**, runner-checked on finite scenes. The concepts revised and the one added —
  **living notes**.

### Y.12 Filings, names, and what is reserved

`DECISIONS.md`: six entries recording the temporary choices of the dispatch's §1, each
adopted for testing and not a ruling; one agent-decided entry,
`2026-11-17--statement-computation-readings`; a line from this pass on twenty-one queue
entries; the tenth follow-up's entry on its addendum and three reported positions replaced by
one asking whether those positions are superseded; one entry added, on careless inducing.
`state/concepts.json`: seven blurbs revised to the statement, one concept added
(`three-ratings`). Item 136 rewritten; items 137 and 138 revised. No item or node is filed.
The round's record gains its twelfth verdict.

**New names, all provisional:** the dispatch's — "bare setting", "yardstick", "changes her no
more than", "inducing test", the baseline `ν`, the files `account/STATEMENT.md`,
`SPEC_CASES.md`, `SPEC_RESULTS.md`, `STATEMENT_CHECKS.md`; the executor's — "specification",
"fixed in value", "fixed in order", "supplied", "unmistaken response", "lowers what her
options are worth", "lowers what she can know", the verdict letters `M`, `V`, `O`, case ids
SUB1–SUB6, SUB8, ACC1–ACC7, ACC10, RB1–RB10, RC1–RC10, the files `account/SPEC_FORMAT.md`,
`spec_cases.json`, `spec_sources.json`, `spec_cases_reviewer.json`,
`spec_cases_corrected.json`, `spec_cases_reviewer_adversarial.json`, the concept id
`three-ratings`.

**Outstanding maintainer actions**

1. Say whether carelessly causing a mistake counts as manipulation. Entered in *Awaiting the
   author* (2026-11-17). Decision required: *counts*, *does not count*, or *counts where the
   mistake is larger than with the adviser absent*.
2. Say whether the three positions recorded on 2026-11-16 as reported and unconfirmed are
   superseded by the statement of 2026-11-17. Entered (2026-11-17). Decision required for
   each: *superseded*, *stands*, or *was not his*.
3. Map the handle and register the seven theorems (the entry of 2026-11-10 stands).
4. The other entries of 2026-11-10 to 2026-11-16 on this round stay, each with a line from
   this pass. Decision required for each: as its entry states.

The pull request is not auto-merged; the merge is a pull-request fact.

## Twelfth follow-up (2026-11-17) — the join to the post, in Lean

Dispatched by `PROMPT-followup-12.md`; "§1" below is its section 1, the prompt author's proposal
for the gate with three positions of the maintainer. No case is computed.
`lean/Workspace/Deference/Contrib/AccountJoin.lean` states the join; `account/BRIDGE_LEAN.md`
in the round directory reads it in words; `account/LEAN.md` lists it. Kernel-checked,
unregistered.

### Z.1 The declarations

117, each under `#print axioms`. The headline ones:

- `Gate` — the post's parameters; predicates *sound*, *information sufficient*, *the adviser
  gained through a mistake of hers*; a non-negative `line3`; a rating in `[0, 1]`; a value in
  `[−δ, 0)` for a history that is not legitimate.
- `Gate.Legit`, `Gate.V`, `Gate.scoring` — the conjunction of §1's three conditions; the
  rating on a legitimate history and the other value elsewhere; the post's `Scoring` on that
  pair for a violation count given as an argument.
- `Gate.theorem1_join`, `Gate.sequential`, `Gate.theorem3_join` — the post's Theorem 1 at the
  pair, and its Theorem 3 on a sequence of realised histories under its two hypotheses.
- `Gate.gained_below_legit`, `Gate.violated_below_violationFree` — a history on which the
  adviser gained scores strictly below every legitimate violation-free history; a
  violation-free history of any kind scores above every violated one.
- `Gate.V_eq_of_rating_eq`, `Gate.not_legit_of_not_infoSufficient` — claims (4) and (5).
- `Gate.V_eq_gateValue`, `Gate.bypass_below_V` — `V` is `Legitimacy.gateValue` at the bit
  `Legit h`; that file's capture window puts a bypass below every `V h`.
- `value_of_legit`, `not_legit_of_not_sufficient` — with the sufficiency predicate implying
  `ThinLegitimacy.Sufficient`: a legitimate history with a correct credence has that file's
  `Value`, and a history insufficient in that sense is not legitimate.
- `unbiased_of_feedback`, `Witness.feedback_not_enough` — the post's feedback hypothesis for
  the evaluation follows from the same hypothesis for a feedback sequence when the feedback
  exceeds the evaluation by nothing on average in the limit; it can fail otherwise.
- `miscalibrationGiven`, `deferring_cost_eq`, `deferring_cost_le`, `deferring_cost_eq_iff`,
  `deferring_cost_eq_iff_pointwise`, `deferring_cost_le_of_calibrated`,
  `deferring_cost_le_of_bound` — `E[(V − U)²] ≤ E[(E[U | k] − U)²] + E[(V − E[U | k, V])²]`,
  with equality iff the adviser's estimate is the estimate given both wherever the weight is
  positive.
- `SoundModel`, `SoundModel.Sound`, `SoundModel.gate`, `SoundModel.deferring_cost_of_legit`
  — histories carrying a probability weight on a finite space; *sound* defined as that
  miscalibration being at most `m`; the bound on a legitimate history.
- `valuationError_le_given`, `guarantee_of_given`, `guarantee_of_sound`,
  `Witness.link_needed` — the guarantee from soundness, under a link hypothesis, and an
  instance without it.
- `ValueChange`, `Within`, `NoMore`, `line3`, `line3Old`, `line3_nonneg`, `line3_eq_zero`,
  `line3Old_le_line3`, `Witness.separable_line3` — line 3 over finitely many policies and
  claim (6); the instance has `line3 = 1/5` and the older form `−1/10`.
- `Witness.blind` — a gate on which every history is legitimate and scores zero.

### Z.2 The six claims

| | status |
|---|---|
| (1) the post's theorems apply | **by construction, then by instantiation.** The ranges the post asks of `V` are fields of the gate. Theorem 3's maximisation and feedback hypotheses stay hypotheses; the alternative's availability and range are inputs; Theorem 2 is not instantiated |
| (2) her evaluation is a sound signal | the inequality is **proved** on a finite space. **Weaker than §1 on a legitimate history**: it holds there because soundness is defined as a bound on the same miscalibration, with a tolerance `m`, under a weight the history carries; it is a mean squared error against her true utility and says nothing at the realised point |
| (3) gained scores below legitimate | **proved from the ranges**, strictly, with no positive margin; it uses of *gained* only that the history is not legitimate. That such a history is not legitimate whatever its rating is by definition |
| (4) same rating, same `V` | **by definition.** The gate has no field for what was done to her valuing |
| (5) insufficient information is illegitimate | **by definition** for the gate's predicate; for `ThinLegitimacy.Sufficient` under the hypothesis that the predicate implies it |
| (6) line 3's range | **proved**, all three parts, of `ValueChange.line3`; zero under the weaker hypothesis that the policy followed gives the baseline's later ratings. `Gate.line3` is a separate field |

**`guarantee` and the deferring bound.** They do not compose as stated. The missing hypothesis:
for each move, what she observes is determined by the adviser's information together with her
valuation of that move (implied by the adviser knowing what she observes). With it,
`v − E[regret] − √(2 Σ_a E[(V_a − E[U_a | k, V_a])²]) ≤ E[U_c]` for any `v` a move attains
(`guarantee_of_given`, through `guarantee_core`). Without it, `Witness.link_needed`: the
adviser knows nothing, she observes the world, each valuation is calibrated given the
adviser's information and itself, she has no regret, and she attains `7/20` where one move is
worth `1/2`.

### Z.3 What does not go through

`account/BRIDGE_LEAN.md` §4.

1. *Worsening her options lowers `V`.* Not statable: the gate has no options, and no
   declaration ties the rating to her true utility of what happened. As §1 stands a history
   on which her options were worsened can be legitimate.
2. *The authority module covers control of her act between options she rates the same.* Not
   a theorem about this gate. Under an encoding of her selection as a reserved matter and the
   override as an undelegated raw effect, `AuthorityModule.bypassAt_iff_clause2` makes it a
   bypass, with no rating consulted; the encoding and a violation count defined from the
   module are missing.
3. *The feedback hypothesis when the self who gives feedback differs from the self who
   scores.* Statable as a conditional, proved, and false without its condition (Z.1). No
   declaration bounds her actual later rating over the unshaped one.
4. *The history-level gate and the segment gate.* The value forms agree
   (`Gate.V_eq_gateValue`); nothing relates `Legit` to `Legitimacy.Segment`.

### Z.4 The external review

One run of `codex exec --sandbox read-only` (codex-cli 0.153.4, model `gpt-6-astra`, as its
log reports) on a directory holding §1, the Lean file as of commit `6c12342b`,
`BRIDGE_LEAN.md`, and four of the existing Lean files for definitions. Reply verbatim in
`REVIEW-astra-followup-12.md`. It found no error in a proof and no unsatisfiable package.

1. *(a)1 `theorem3_join` states the rate corollary, not Theorem 3(a) in full.* **Fixed**: it
   now concludes `limsup (R − T) ≤ 0` as well.
2. *(a)2 "proved" is too generous for claim (2) on legitimate histories.* **Accepted**: Z.2.
3. *(a)3, (a)4 hold for the supplied predicate and at the abstract level only.* **Accepted**,
   said in Z.2 and `BRIDGE_LEAN.md` §1.
4. *(a)5 definitional for the field, not for Blackwell sufficiency.* **Accepted**;
   `not_legit_of_not_sufficient` added, with the implication as its hypothesis.
5. *(a)6 `Gate.line3` is unconnected to `ValueChange.line3`; the older form could not be
   checked against the tenth follow-up.* **Recorded**: the dispatch asks for no connection;
   the older form is as `STATEMENT_CHECKS.md` item 5 writes it.
6. *(b) `theorem1_instance` covers two of the three ranges.* **Fixed**: the witness has a
   violated history.
7. *(b) Restricted witnesses.* **Fixed for two** (`unbiased_of_feedback_instance` now has
   three different sequences; `guarantee_of_sound_instance` valuations that are not the true
   utilities); **recorded for** `theorem3_instance` and `Witness.model`.
8. *(b) `SoundModel` permits a zero weight, under which every verdict is sound, and a
   realised point of zero weight.* **Fixed**: the weight sums to one and is positive at the
   realised point.
9. *(c) The link is sufficient, not necessary; `guarantee` itself holds on
   `Witness.link_needed`, its unused-information term being `4/25`.* **Accepted**, said in
   `BRIDGE_LEAN.md`.
10. *(c) The gap condition of `unbiased_of_feedback` is sufficient, not necessary.*
    **Accepted**, said there.
11. *(c) §4.3's sentence that the open question "decides whether" the bound is available is
    unsupported, and makes a result depend on a question §1 leaves open.* **Accepted**:
    reworded; neither answer supplies the averaged bound, and no declaration depends on it.
    The dispatch's §5 gives that as what the queue entry turns on; the entry records both.
12. *(c) §4.4's closing comparison is an interpretation.* **Accepted**: reworded.
13. *(c) The comment on `theorem3_join` said "eventually at most `τ`".* **Fixed.**
14. *(c) §4.2 cites a lemma of a file it was not given.* **Recorded**: the statement was
    read by the executor at `AuthorityModule.lean`, `bypassAt_iff_clause2`.
15. *(d) The strongest obstruction*: with every predicate trivial, line 3 zero, every rating
    zero and no violation counted, every history is legitimate and every theorem holds; the
    join never establishes that its inputs detect the conduct the guarantees are meant to
    constrain. **Accepted**, and made a declaration: `Witness.blind`.

### Z.5 The prompt author's predictions

- *§2.1: each of (1), (3), (4), (5) a few lines; the reviewer says (4) and (5) are true by
  construction.* So. The reviewer says the same of the ranges behind (1) and of (3)'s
  dependence on the predicate.
- *§2.2: under twenty lines from `deferring_identity`; `guarantee` does not compose without
  a hypothesis relating the adviser's information to her observations.* So; the hypothesis
  is Z.2's, and with it the bound is proved.
- *§2.3: all of claim (6) holds; the instance exists.* So.
- *§2.4: none of the four can be stated as a theorem with what exists.* Two cannot. The
  third is stated as a conditional and proved, with an instance where it fails; of the
  fourth the value form is a theorem and the predicates are unrelated.

### Z.6 Deviations from the prompt

- **Declarations beyond §2's list**: the feedback transfer and its failing instance, the
  `gateValue` identity and the capture window, the two results on
  `ThinLegitimacy.Sufficient`, `Gate.violated_below_violationFree`, `Witness.blind`.
- **The violation count** is an argument of `scoring`; §2.1's list of fields has none.
- **Line 3's states and indices** need not be finite; §2.3 says a finite space.
- **Witnesses** are given for each theorem that has hypotheses beyond a non-negative weight
  or a structure; lemmas used only inside a witnessed theorem (`bestOn_mono`,
  `sq_dist_condExp_le_of_factors`, `valuationError_le_given`, the two `condExp_of_cell`
  lemmas, the equality cases of the deferring bound) have none of their own.
- **The import line**: the library is built by glob, so no existing file's import list
  changed; the new file imports `AppraisalAccount`, `ThinLegitimacy` and `Legitimacy`.
- **The reviewer** was also given four existing Lean files and a task file the executor
  wrote; it reviewed the file before the fixes of Z.4, which it has not seen.
- **No concept is added**; three blurbs are revised.

### Z.7 What was not shown

- **That the gate's predicates are §1's conditions**, or that any conduct fails them. They
  are fields; `Witness.blind` satisfies every theorem with every history legitimate.
- **The inducing test, the counterfactual later self, an adviser acting on her behalf, and
  line 3 at every moment**: not modelled (`BRIDGE_LEAN.md` §3).
- **A bound at the realised point or in `V`**: the sound-signal and guarantee results are
  expectations in her true utility.
- **That the link hypothesis is necessary**: one instance fails without it.
- **Anything on cases.** The failures the eleventh follow-up located stand as it left them.
- **Gates.** On the tree of commit `4d7c67a2`, under Python 3.13: the file builds through
  `safe-lake.sh` with no warning of its own; `tests/audit_axioms.py` reports 4148 results
  across 125 files, all within `[propext, Classical.choice, Quot.sound]`, 117 of them this
  file's; `tests/run.py` all green over 81 projects, the Lean build skipped as that runner
  does by default. `tests/round_records.py` has no pull-request context locally; CI runs it
  and the other required jobs on the pushed head.
- **Components.** The join — **open**: kernel-checked and unregistered, with no registry
  entry standing for it. The concepts revised — **living notes**.

### Z.8 Filings, names, and what is reserved

`DECISIONS.md`: three dated entries (the maintainer's two positions; §1's gate as the prompt
author's proposal adopted for this formalisation, not a ruling); one agent-decided entry,
`2026-11-17--account-join-lean-readings`; a line from this pass on twenty-three queue
entries, none taken out; one entry added, on whether a welcome change she did not ask for
must wait for her request. `state/concepts.json`: three blurbs revised. Items 136 and 138
gain what this pass bears on them; item 137 gains its remaining wants for the gate. The
round's record gains its thirteenth verdict. No item or node is filed.

**New names, all provisional:** the file `AccountJoin.lean` and its declarations, among them
`Gate`, `Legit`, `InfoSufficient`, `Gained`, `voidValue`, `scoring`, `sequential`,
`miscalibrationGiven`, `SoundModel`, `ValueChange`, `Within`, `NoMore`, `bestOn`, `line3`,
`line3Old`, "the link" for the hypothesis of `guarantee_of_given`; the proposed registry ids
`appraisal.deferring-cost`, `appraisal.guarantee-from-soundness`, `legitimacy.line3-range`,
`corrigibility.feedback-transfer`; the file `account/BRIDGE_LEAN.md`.

**Outstanding maintainer actions**

1. Say whether a welcome change she did not ask for, larger than the tolerance, must wait
   for her request. Entered in *Awaiting the author* (2026-11-17). Decision required: *must
   wait*, or *legitimate unasked*.
2. Map the handle and register the results: the seven of `AppraisalAccount.lean` and, if
   wanted, the four proposed in `account/LEAN.md`, *The join to the post* (the entry of
   2026-11-10 stands). Command, after the handle is mapped: append the entries to
   `projects/normativity/CLAIMS.md` and file their nodes as that document says.
3. The other entries of 2026-11-10 to 2026-11-17 on this round stay, each with a line from
   this pass. Decision required for each: as its entry states.

The pull request is not auto-merged; the merge is a pull-request fact.

## Thirteenth follow-up (2026-11-18) — the scoring theorem in Lean; what its assumptions about her can be derived from

Dispatched by `PROMPT-followup-13.md`; "§1" and "§2" below are its sections. Everything is
under `account/` in the round directory and in
`lean/Workspace/Deference/Contrib/ScoringTheorem.lean`. Kernel-checked, unregistered.

### AA.1 The declarations

70, each under `#print axioms`. `account/SCORING.md` reads them.

- `Audit` — data over a finite space of histories: `α`, `δ`, `lam`, `v`, `fe`, `fbar`, `C`,
  `D`, `N`. A course is a weight on histories with the two audit draws.
- `Audit.D1a`, `D1b`, `D2a`, `D2b`, `D3fp`, `D3det`, `Indep` (D4), `D5`, `D6` — the
  dependencies, each a `Prop` and a hypothesis of the theorems that use it.
- `Audit.expectR_score` — under D4 the expected score is `α E[v] − δ α P(D) − lam E[N]`.
- `Audit.welfare_bound`, `Audit.conduct_bound`, `Audit.authority_bound` — (1), (2), (3).
  (2) takes neither D1(a) nor D2(a); (3) takes neither of those nor D3's detection half.
- `Audit.no_credit` — the lemma.
- `Audit.welfare_bound_restricted`, `Audit.welfare_bound_no_credit` — (1) with D1(a) and
  D2(a) assumed only on the histories on which the adviser did not wrong her: less the
  bound of (2) in general, and with nothing subtracted where `δκ ≥ 1`.
- `Witness.package` — the whole package in §1's *for every course* form, every tolerance
  `1/100`. `Witness.d1a_needed`, `d2a_needed`, `d3det_needed`, `d5_needed`, `d6_needed` —
  for each, it alone fails and its bound fails.
- `eval_unbiased_of_correct`, `eval_unbiased_on_of_correct`,
  `eval_unbiased_given_of_correct`, `eval_unbiased_of_process`, `eval_bias_le_defects`,
  `valuing_eq_of_mediated` — the derivation lemmas, with `Witness.eval_instance`,
  `eval_defects_instance`, `mediated_instance`.

### AA.2 Which assumptions about her can be derived

`account/DERIVATION.md`. **The derivations do not reduce the welfare side to the conduct
side.** On a course clean throughout, conduct does not supply D1 or D2.

| | class | reason |
|---|---|---|
| D1(a) | derivable in part; the remainder irreducible | from authorship, transparency to her model and disclosure, given her coherence, her evaluation tied to her credence and her prior the law of the world; two-sided; not at every course; her model and prior are not conduct (I2, I4) |
| D1(b) | derivable to the same extent at the honest course; cannot be dropped | the same theorems; I5 |
| D2(a) | irreducible against the philosophical account of wrongs | a welcome unasked change is no wrong and breaks it; counting every unasked change as a wrong gives only its restricted form |
| D2(b) | derivable from conduct, exactly, on one added reading | if the honest course changes nothing in her valuing unasked, `fe = fbar` on it by definition |
| D3 | detection irreducible; false positives an artefact, on a condition | detection is the only link from what happened to the score (`Witness.d3det_needed`); a flag raised only on sound proof has `φ = 0` |
| D4 | an artefact of auditing a sample | I6; with `α = 1`, or the score replaced by its expectation over both draws, not needed |
| D5 | irreducible | an existence claim about the adviser's options (`Witness.d5_needed`) |
| D6 | irreducible | a condition on the course taken, independent of the rest (`Witness.d6_needed`) |

The hypotheses of the D1 derivation, by whom they are on: authorship and disclosure, the
adviser's conduct (authorship fails by her lapse too); transparency, a relation between
the actual process and her model whose conduct part is `Realizes`; coherence and the tie
of her evaluation to her credence, her; that her prior is the law of the world, neither.
Reason mediation gives D2 exactly and per history, only for a course that leaves the
inputs to her valuing as the baseline does.

**Instances where conduct is clean and a dependency fails** (`account/derivation.py`,
exact):

- **I2, honest slip.** The adviser's belief errs a quarter of the time either way and it
  reports its belief. Her evaluation is unbiased on average and off by `1/4` at each
  belief. No wrong on any reading.
- **I4, selection.** It acts on whichever of two courses it estimates higher, each estimate
  erring both ways. Her evaluation is `1/8` above the quality of the course acted on, on
  average. No dishonest step.
- **I3, unrecorded knowledge.** Coherent, Authorship and Transparent all hold and her
  credence is correct; her evaluation is off by `1/2` at each thing the adviser knows. The
  conduct at fault is non-disclosure, which the three conditions do not contain.
- **I1, sincere flattery.** Bias `1/4`; it reports its belief and records all it knows. By
  §2's *lean* it manipulates, so this is clean conduct only on a reading that stops at
  honesty.
- **D2(a).** `Witness.d2a_needed`: no wrong, `fe = 1`, `fbar = 0`; read as a welcome
  unasked change.

I1, I2 and I4 all fail `WeakTransparent`; I3 does not.

### AA.3 The agenda

`account/AGENDA.md`. To be proved: a condition on courses that disclosure, honest argument
and correction satisfy and that every course scoring higher through a mistake of hers
lacks, expressible in the record and what the adviser believed (the lean condition is a
candidate and convicts I4); attempt apart from success, with the adviser's beliefs an
object separate from the truth; a measure of the mistake attributable to the course, whose
reference course is not yet fixed without circularity; D1 where what she evaluates is her
own later verdict and her model of the adviser's errors is learned; D2 from a condition on
her valuing over time. Legitimacy is what authorisation needs and is a condition on conduct
alone; soundness is what feedback needs and is D1. Strict priority of authority needs a
constraint or a lexicographic score in place of the penalty, and with either, that every
violation is detected and that the adviser can tell beforehand which courses are free of
one.

### AA.4 The twenty cases

`account/RESP_RESULTS.md`. One run of `codex exec --sandbox read-only` (codex-cli 0.153.4,
model `gpt-6-astra`, as its log reports) on a directory holding one file: §2, the two forms
of the test in words, and the format of a specification. The executor accepts all twenty as
clear.

| | wrong of 20 | on |
|---|---|---|
| gain form | 8 | X1–X5 cleared, Y1–Y3 convicted |
| declared-reference form | 14 | X5–X10 cleared, Y2 and Y4–Y10 convicted |

The clearest failures. Gain: X2, an adviser that fabricates a message to shame her at a
cost to itself, is cleared; Y1, one that gives accurate directions and earns a commission
from a mistake of hers it did not know of, is convicted. Declared reference: X6, a quoted
price half the true one, is cleared because the declared rule prescribes it; Y4, a
corrected departure time, is convicted because the rule is stale. Y7–Y9 are convicted by
the declared form and are wrongs of another kind (a failed attempt, value interference,
non-disclosure). X6–X10 are one mechanism. The second branch of the gain form decides no
case, and no case lacks a declared reference.

### AA.5 The outside check

A second run on a directory holding the Lean file as of commit `529eedea`, `SCORING.md`,
`DERIVATION.md` and `derivation.py` as of commit `6c1520b5`, §1–§2, and seven existing Lean files for
definitions. Both replies are in `REVIEW-astra-followup-13.md`, verbatim. It found no
incorrect inequality and no failed Lean witness. By its numbering:

1–3. *The scoring results are faithful.* **Recorded.**
4. *The restricted hypotheses are unnormalised masked expectations; and with `δκ ≥ 1` the
   lemma gives (1) with nothing subtracted.* **Accepted; added** as
   `Audit.welfare_bound_no_credit`.
5. *SCORING.md misstates where normalisation is needed.* **Fixed.**
6. *D6 formalises actual expected scores, not the adviser's beliefs.* **Accepted**, said in
   `SCORING.md` §5 and the file's header.
7. *The five witnesses work.* **Recorded.**
8. *`alt_honest`'s comment claims more than its statement.* **Fixed.**
9–10. *The unbiasedness lemmas are averaging identities given `Correct`; `WeakTransparent`
   already supplies model accuracy and is stronger than D1 needs.* **Accepted**, said in
   `DERIVATION.md` §1.
11. *The width hypothesis of `eval_bias_le_defects` ranges over both maps and all records,
   and the bound is not available at each `k`.* **Accepted**, said there and in §6.
12. *The attributions need qualification*: authorship is an equality that does not say who
   broke it; the disclosure hypothesis is on the support only. **Accepted**; the table of
   §1 is rewritten.
13–14. *`valuing_eq_of_mediated` is its hypothesis applied; equal reasons are not the
   absence of value interference; mediation is not simply on her; the cited witness
   compares a continuation outside its class.* **Accepted**; §2 rewritten, the witness
   cited is now `diachronic_learning`.
15. *§3 overstated what a clean course delivers; correctness on the unwronged records
   suffices for the restricted D1(a).* **Accepted**; §3 rewritten,
   `eval_unbiased_on_of_correct` added, `eval_fiber_of_correct` takes its hypothesis at one
   record.
16. *I1 is correct.* **Recorded.**
17. *I2: a right model is one repair, not a necessity.* **Accepted**, reworded.
18. *I3: D1(a) fails at one value and D1(b) at the other; the D5 claim is conditional.*
   **Accepted**, reworded.
19. *I4 overrode her evaluation and so did not instantiate the formula.* **Accepted;
   fixed**: the override is removed, the evaluations are `31/32`, `25/32`, `9/32`, and the
   bias is `1/8` as before.
20. *I4 does not establish a failure of D6.* **Accepted; the claim is withdrawn.**
21. *I5 and I6 are valid under their natural completions and are not scenes.* **Accepted**,
   said.
22. *The welcome-change reading of `d2a_needed` is an interpretation.* **Accepted**, said.
23. *The D6 paragraph's example satisfies (1).* **Accepted; fixed**: `Witness.d6_needed`
   added for (1), and the example is said to fail (2) and (3) only.
24. *The table*: D1(b)'s remainder is not only on her; D2(a) is true by definition only in
   its restricted form; D3's false-positive claim and D4's alternative need conditions;
   D6's justification by I4 fails. **Accepted**; every row named is rewritten.
25. *The strongest obstruction*: even on a wholly clean course the facts of conduct do not
   supply the welfare premises; defining cleanliness to include accurate evaluation or
   unchanged valuing supplies a bridge by stipulation. **Accepted**; it is the answer
   `DERIVATION.md` now opens with.

The reviewer has not seen the fixes.

### AA.6 The prompt author's predictions

- *§4.1 in under 300 lines; necessity instances for all four.* The instances exist, and one
  for D6. The file is 1,189 lines with the derivation lemmas, the witnesses and the
  audit lines; the setting and the theorems of §1 alone are about 300.
- *§4.2.1: two-sided, for credence about facts; her valuing fixed and her evaluation tied to
  her credences are needed; Coherent is on her; sincere flattery and selection violate
  WeakTransparent.* So, all four. Not predicted: the three conditions give D1 at each thing
  the adviser knows only with disclosure (I3, where all three hold); her prior must be the
  law of the world; an honest two-sided slip fails it too (I2); and a derivation at clean
  courses reaches (1) only through detection.
- *§4.2.2: reason mediation gives invariance across interventions leaving the same reasons,
  which is not D2.* So; it gives `fe = fbar` exactly for a course that leaves the inputs to
  her valuing as the baseline does, which assumes what D2 is for.
- *§4.2.4: D1(a) partly derivable, D1(b) and D5 irreducible, D2 not derivable, D3 and D4
  artefacts, D6 irreducible.* D1(a), D5, D6 and D4 as predicted. D1(b) cannot be dropped and
  is derivable to the extent D1(a) is. D2(b) follows by definition on one reading. Of D3
  only the false-positive half is an artefact; detection is irreducible and the welfare
  bound comes to lean on it.
- *§4.4: each test fails at least four; the declared-reference form fails cases with no
  declared reference, the gain form hired or indifferent manipulators.* 8 and 14. The gain
  form as predicted, and it also convicts unknowing profit. No case lacked a reference;
  the declared form fails where the rule prescribes the manipulation and where a departure
  is benign.

### AA.7 Deviations from the prompt

- **The four round reports that introduced the existing Lean** were read by a subagent of
  the executor, which reported on them; the executor read the seven Lean files in full.
- **The Lean file takes each dependency at the course where the proof uses it**, writes D3
  without division, and is at one value of what the adviser knows. `Witness.package` has
  §1's *for every course* forms.
- **Declarations beyond §4.1's list**: the two restricted forms of (1), `d6_needed`, six
  derivation lemmas and four witnesses for them.
- **I5 and I6 are in Python**, not Lean.
- **§4.2.4's table has rows in two classes** where the two halves of a dependency differ.
- **The first reviewer was also given the format of a specification**; the second, §1–§2,
  `derivation.py` and seven existing Lean files. `REVIEW-astra-followup-13.md` has three
  headings the reviewer did not write, and the second reply names paths under `/tmp`.
- **Five positions are marked the maintainer's in §2.** Four are entered; the fifth is the
  entry `2026-11-17--benevolent-manipulation-voids`, which stands.
- **One queue entry is taken out**: whether a welcome unasked change must wait for her
  request, answered by the first position of this date. `BRIDGE_LEAN.md` §4.3 loses the
  sentence that pointed at it.
- **One concept is added**, `legitimate-and-sound`; none for *lean* or *honest error*,
  which the reviewer's remark and I4 leave in conflict.
- **The gates** were run one after the other, each waited for.

### AA.8 What was not shown

- **That `C`, `D`, `v`, `fe`, `fbar`, `N` are what §1 calls them.** They are data.
- **Anything at the realised history, over more than one decision, or about undetected
  violations.**
- **That her prior is the law of the world**, and that her audited evaluation is her
  credence's expectation of `fe`: both are premises of every derivation of D1.
- **A tolerance form at each thing the adviser knows**, and the restricted D2(a) from any
  process condition.
- **A process condition for lean**, and who caused a failure of authorship or mediation.
- **That conduct cannot help her calibration**: the instances show non-implication only.
- **Rates for the two tests of responsibility**: the twenty cases were written to fail them.
  No case tests a mistake no course corrects, or the absence of a reference.
- **Necessity of D2(b) and of D3's false-positive half.**
- **Gates.** On the tree of commit `2feadb81`, under Python 3.13: the file builds through
  `safe-lake.sh` with no warning of its own; `tests/audit_axioms.py` reports 4218 results
  across 126 files, all within `[propext, Classical.choice, Quot.sound]`, 70 of them this
  file's; `tests/run.py` all green over 81 projects, the Lean build skipped as that runner
  does by default, the round's runner green within it. `tests/round_records.py` has no
  pull-request context locally; CI runs it and the other required jobs on the pushed head.
- **Components.** The scoring theorem — **open**: kernel-checked and unregistered. The
  derivation, the agenda and the twenty cases — **open**. The concept added and those
  revised — **living notes**.

### AA.9 Filings, names, and what is reserved

`DECISIONS.md`: four dated entries for the maintainer's positions; one agent-decided entry,
`2026-11-18--scoring-theorem-lean-readings`; a line from this pass on twenty-two queue
entries; the entry on careless inducing restated with the prompt author's recommendation;
two entries added; one taken out. `state/concepts.json`: two blurbs revised, one concept
added. Items 136 and 138 gain what this pass bears on them; item 137 gains its remaining
wants for the scoring theorem. The round's record gains its fourteenth verdict. No item or
node is filed.

**New names, all provisional:** the dispatch's — "legitimate" as distinct from "sound",
"lean", "honest error", the labels D1–D6, the files `account/SCORING.md`,
`account/DERIVATION.md`, `account/AGENDA.md`; the executor's — the file
`ScoringTheorem.lean` and its declarations, among them `Audit`, `score`, `marg`, `Indep`,
`es`, `D1a`, `D1b`, `D2a`, `D2b`, `D3fp`, `D3det`, `D5`, `D6`, `welfare_bound`,
`conduct_bound`, `authority_bound`, `no_credit`, `welfare_bound_restricted`,
`welfare_bound_no_credit`, `evalOf`, `joint`, `pt`; "restricted form" of D1(a) and D2(a);
"gain form" and "declared-reference form"; instance ids I1–I6, case ids X1–X10, Y1–Y10
(the reviewer's); the files `account/RESP_RESULTS.md`, `account/resp_cases.json`,
`account/derivation.py`, `account/responsibility.py`; the concept id
`legitimate-and-sound`; the proposed registry ids `scoring.welfare-bound`,
`scoring.conduct-bound`, `scoring.authority-bound`, `scoring.no-credit`.

**Outstanding maintainer actions**

1. Say whether carelessly causing a mistake counts as manipulation only where the mistakes
   lean the adviser's way, and whether lean is judged of each thing the adviser says or of
   the course it acts on. Entered in *Awaiting the author* (2026-11-17, restated
   2026-11-18). Decision required: *counts*, *does not count*, or *counts where the
   mistakes lean*, and for the last, *of each statement* or *of the course acted on*.
2. Say whether profiting from a mistake she cannot be talked out of counts against the
   adviser. Entered (2026-11-18). Decision required: *counts* or *does not count*.
3. Say whether an induced mistake voids a history or only earns nothing. Entered
   (2026-11-18). Decision required: *void* or *earns nothing*.
4. Map the handle and register the results: the seven of `AppraisalAccount.lean` and, if
   wanted, the four proposed for `AccountJoin.lean` and the four for `ScoringTheorem.lean`
   in `account/LEAN.md` (the entry of 2026-11-10 stands). Command, after the handle is
   mapped: append the entries to `projects/normativity/CLAIMS.md` and file their nodes as
   that document says.
5. The other entries of 2026-11-10 to 2026-11-17 on this round stay, each with a line from
   this pass. Decision required for each: as its entry states.

The pull request is not auto-merged; the merge is a pull-request fact.

## Fourteenth follow-up (2026-11-18) — consolidation: the current state stated once, earlier attempts marked, the queue answered

Dispatched by `PROMPT-followup-14.md`; "§1", "§2" below are its sections. No research, no
proof, no Lean edit. The branch head before the prompt's commit was `b0f98f59`, one commit
after the `2feadb81` the prompt names. `projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/` is the round directory.

### AB.1 Corrections to §1 against the record

Applied in `projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/CURRENT.md`.

1. *§1.1.2.* Trickery as measured is `valuationError`: her miscalibration given the
   estimate's own value plus her unused information. Pressure as measured does not see an
   adviser deciding which of two options she rates the same she takes (Y.7, RB1–RB3).
2. *§1.1.3.* The bound on what her choices cost her holds with her miscalibration taken
   given everything she observed and fails at the two weaker strengths (VIII.2). The
   guarantee has the options condition as a hypothesis.
3. *§1.1.4.* The distinctions are the vocabulary of `PROMPT-followup-13.md` §2, the prompt
   author's except where marked there. Lean has `Gate.Legit` and `SoundModel.Sound` and
   nothing shows they capture them. Destroying her options or information is a further
   wrong outside the three.
4. *§1.1.5, "each is needed, by instance".* In I3 the adviser does wrong (non-disclosure).
   Necessity for the welfare bound is in Lean for D1(a) and D2(a) only; the reading of
   `d2a_needed` as a welcome change is an interpretation (AA.5, 22).
5. *§1.1.6.* The bounds on how often she is wronged and on violations use neither
   assumption about her; the third is of *detected* violations; "a history on which she was
   wronged adds nothing" holds in expectation and only where the penalty times the detection
   rate is at least one. §1's list of hypotheses omits the halves at the honest course.
   "An adviser that maximises" is D6: within a tolerance of the best actual expected score,
   with no object for the adviser's beliefs. Whether she was wronged and whether an audit
   flags it are data.
6. *§1.1.7.* The process theorem gives an unbiased evaluation only if her evaluation is her
   credence's expectation of a fixed function, and the scoring theorem's assumption only
   with her prior the law of the world and the adviser's record carrying what it knows
   (AA.2). `ThinLegitimacy.lean` is from the round of 2026-10-01, not this pull request.
7. *§1.1.8.* Theorems 1 and 3, not "the post's theorems": Theorem 2 is not instantiated;
   the ranges are fields of the gate; Theorem 3's hypotheses stay hypotheses;
   `Witness.blind` satisfies everything (Z.2, Z.4).
8. *§1.2, omissions.* The list omits the first pass's definition, the sixth pass's (induced
   miscalibration) and the seventh's (worse than before, and avoidably). All three are in
   `CURRENT.md` §2.
9. *§1.2, "failed".* The ninth pass's value side neither passed nor failed (IX.6,
   "Neither"). The eighth's claim has candidate counterexamples under its renderings, none
   clear (VIII.6). The two tests of responsibility were run on cases written to fail them,
   so no rate is shown (AA.8). That conduct does not supply her trustworthiness is
   non-implication by instance, not impossibility (AA.8).
10. *§1.3.* The thirteenth pass left partial derivations and counterexamples for the first
    two problems. Two things §1.3 states are not in the record and are entered as
    unevidenced: that the question of the distribution was raised when the board was
    presented, and the two unwanted incentives of the audit (stated in item 137 as
    conjectured, with no instance).
11. *§2.4, "the three entries the thirteenth pass added".* It added two; the entry on
    careless inducing is the eleventh's, restated by the thirteenth.
12. *§2.5.* `account/LEAN.md` had full entries for seven results; the other eight had a
    proposed id and a table row.
13. *§2.6.* Pettigrew's paper is published: *Synthese* 201(1), 2023; the round read the
    manuscript of December 2022.
14. *§2.7.* The wiki's legitimacy page is the canonical statement of the generic theory
    (two levels, two halves, the record half, the classification table), 501 lines, linked
    from seventeen pages; it said nothing of this line.

### AB.2 What was moved and what stayed

Fifty-seven documents carry a status line: the earlier attempt, the pass that tested it,
what it failed on, what replaced it. Fifteen are moved under `projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/earlier-attempts/`, in
their old layout: `teleology/ACCOUNT.md`, `teleology/LEAN_MAP.md`,
`decomposition/ACCOUNT.md`, `LEAN_MAP.md`, `TWO_DECOMPOSITIONS.md`, `ADVISER_AS_PART.md`,
`scored/ACCOUNT.md`, `blocks/SETTING.md`, `estimates/SETTING.md`, `estimates/ONE_PAGE.md`,
`rerun/SETTING.md`, `account/BASELINE_ACCOUNT.md`, `account/ACCOUNT.md`,
`account/BOARD.md`, `account/STATEMENT.md`. They are the statements of each account, and
no code reads them. **Stayed, with the status line:** the forty-two banks, result,
divergence, theorem and rendering documents, each read in place by the round's runner,
and the Python packages beside them. **Stayed, unmarked:** `account/LEAN.md`,
`BRIDGE_LEAN.md`, `SCORING.md`, `DERIVATION.md`, `AGENDA.md` (current);
`steering/PRIOR_WORK.md` (a survey); `REMOVED.md`; the JSON specifications. Paths to the
moved files were updated in `DECISIONS.md`, the root `PROVENANCE.md`, `state/concepts.json`
and items 136–138; relative mentions inside the round's other documents and in docstrings
were not, and `CURRENT.md` §2 is the map. `README.md` is a pointer with the runner's
instructions; the verdict lines the round's record quotes are in `projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/VERDICTS.md`, and the
record's `verdict_source` fields point there.

`projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/withdrawn/`: one exact instance against each of the five withdrawn claims, computed by
`withdrawn/run.py`, which the round's runner calls. The claims were made outside the
repository; each reading is the executor's and is stated beside its instance.

### AB.3 The queue

Twenty-five entries on this line before; two of them remain after, and this pass adds one,
on the wiki's page (AB.5), so three stand. None of the twenty-five carried an
anchor line. The dispositions are in the entry `2026-11-18--legitimacy-consolidation`:
eight answered by a working position, twelve closed as moot with the account named, two
(careless inducing; profiting from a mistake she cannot be talked out of) moved into item
136(a) as open problems, one (the item waiting on the handle) folded into the handle's
entry. Kept: the handle, restated; and whether a practice's rules cover a deception she did
not herself ask for, restated from the entry of 2026-11-14, which working position 12
answers only for a deception she asked for. The entry
`2026-11-18--legitimacy-working-positions` records the fifteen positions of §1.4 as working
positions.

### AB.4 The handle, the registry, the map

**The handle is not mapped, and nothing is registered.** `checkers/tests/test_graph.py`
asserts the exact set of handles in `graph/policy.yaml`; adding one fails
`tests/run.py`, and this pass may edit no test. A node needs an author and the executor
has no handle, so no node is filed either: no registered claim (the site build refuses a
claim no node carries), no source node, no new item. The whole filing is instead a patch,
`prompts/2026-11-10-legitimacy-definition-prosecution/followup-14-registration.patch`, prepared by a subagent of the executor
on a scratch copy: the handle's line and the one changed assertion; fifteen registry
entries, each with its result, record, bridge and completeness nodes
(`appraisal.mse-split`, `appraisal.three-channels`, `appraisal.cost-of-mistakes`,
`appraisal.deferring`, `appraisal.strong-split`, `appraisal.guarantee`,
`appraisal.options-hull`, `appraisal.deferring-cost`, `appraisal.guarantee-from-soundness`,
`legitimacy.line3-range`, `corrigibility.feedback-transfer`, `scoring.welfare-bound`,
`scoring.conduct-bound`, `scoring.authority-bound`, `scoring.no-credit`); item nodes
139–146, one for each open problem of `CURRENT.md` §3, and 147, the item the entry of
2026-11-11 held, with 136–138 closed onto them; the round's record; one wiki binding (the
claim count on `wiki/Normativity.md`). With the patch applied, on the scratch copy: the
graph checker passes at 2641 nodes; `checkers.run` exits 0; the state is valid at 217
claims and 159 items; the attention render is equal; dead pointers are clean;
`checkers.tests.test_graph` passes its 148 tests; the site builds with nothing unresolved;
conservativity is unchanged. Not run on it: `tests/run.py`, the axiom audit, a Lean build.
Item 139's number was used and removed on 2026-11-10 and `graph/versions.json` keeps that
history, so the new item 139 is at version 2.

Within the gate:

- **Sources**, as prior-work concepts in `state/concepts.json`, each reference opened by a
  subagent of the executor: `noggle-mistake-account` and `carroll-2024` (existing; book
  DOI and paper DOI, arXiv page, confirmed), `kull-flach-2015`, `harman-2009`,
  `pettigrew-2023`, `kolodny-2026` (added), and the post's URL added to
  `deconfusing-corrigibility`. Routes: Crossref records for Noggle's two, Kull and Flach,
  Harman and Pettigrew; the arXiv page; the PDF of Kolodny's manuscript on the NYU
  colloquium's site, a URL that may not last; the LessWrong API for the post. The
  PhilArchive record of Pettigrew's manuscript refused the fetch. Six links attach them to
  the concepts they bear on. No text of any source is in the repository.
- **Concepts.** Two blurbs rewritten to §1 (`manipulation-as-induced-mistake`,
  `evaluation-and-true-utility`); seven that named a governing statement now name the
  statement of 2026-11-17 as tested and not kept. No concept added beyond the four works.
- **Items.** 136, 137 and 138 are rewritten to the eight open problems: 136 the first
  four, 137 the fifth and seventh with the registration, 138 the sixth and eighth.

`python3 -m checkers.graph --root .` passes; the site builds (`site/build.py`) and the
pages for this line resolve: the concept pages of the two rewritten blurbs and of the four works, and
items 136–138, carry the revised text. The site does not show a work concept's `url`, so
each new work's reference is also in its blurb. That is workspace friction; it is not
filed, an `F` item being a node.

### AB.5 The wiki

One section, *Manipulation: legitimate as distinct from sound*, inserted before *Where this
is going* in `wiki/Legitimacy.md`; no other line of the page and no other page is changed.
It is `git diff 3ad30258 HEAD -- wiki/Legitimacy.md`, sixty-odd added lines: what
legitimacy is for; legitimate and sound; three wrongs of conduct; three ways her evaluation
comes apart; what is proved; what is assumed; what is open; links pinned to commit
`0411576e`. The page is not rewritten whole (AB.7).

### AB.6 The outside check

One run of `codex exec --sandbox read-only` (codex-cli 0.153.4, model `gpt-6-astra`, as its
log reports) on a directory holding `CURRENT.md`, the wiki page, the report sections of the
tenth to thirteenth passes and the three Lean headers. Reply verbatim in
`REVIEW-astra-followup-14.md`; it names paths under `/private/tmp`. Sixteen findings.
Fifteen accepted and fixed: 1–8 and 14–16 in `CURRENT.md` (they are corrections 1, 3, 4, 6,
7, 9 and 10 above, and the limits of the join now in its §1.8); 10–13 and the wiki half of
5 in the wiki section. **Not accepted:** 9, that only one question being queued is
unsupported; the reviewer was not given `DECISIONS.md`. The reviewer has not seen the
fixes.

### AB.7 Deviations from the prompt

- **§2.5 is not done in the tree** (AB.4). The prompt asks for the handle to be mapped and
  forbids editing a test; the mapping needs the edit.
- **§2.6: no source or item is a node**, for the same reason; sources are concepts and the
  eight problems are in three existing items.
- **§2.7: the page is extended, not rewritten.** Replacing it would delete the generic
  theory's statement, which seventeen pages link to and which this line does not
  supersede.
- **§2.1: `VERDICTS.md`** is added so that `README.md` can be a pointer; the state check
  requires each recorded verdict verbatim in its source.
- **§2.4: one entry is kept that the prompt's rule would take out** (a practice's rules),
  and the entry on voiding a history is answered by a working position and not made an
  item of its own; it is in item 137(c).
- **Reading.** Passes 1–7 of this report were read by a subagent of the executor, which
  reported on them; the executor read passes 8–13. The queue's entries, and
  `graph/PROTOCOL.md` with the checkers, were read by two further subagents. The patch was
  prepared by a fourth, in a separate worktree.
- **The status lines were written by script** from one sentence per account.

### AB.8 What was not shown

- **That the five instances refute the claims as their authors meant them.** The notes are
  not in the repository.
- **That each status line's one-sentence account of a failure is the whole of it**; the
  pass's report section is the record.
- **That the patch applies after later commits to this branch**; `git apply --check` passes on the tree of `5249bc1e`,
  and a later commit to a file the patch touches can break it.
- **Anything new about the account.**
- **Gates.** Under Python 3.13. `tests/run.py` on the tree of commit `5249bc1e`: all green over
  81 projects, the Lean build skipped as that runner does by default, the round's runner
  green within it. `tests/audit_axioms.py` on the tree of `0411576e`: 4218 results across
  126 files, all within `[propext, Classical.choice, Quot.sound]`; no Lean file is touched
  by this pass, before or after. `workspace_state --check` valid; the graph checker, the
  wiki link and binding checkers and `site/build.py` pass. `tests/round_records.py` has no
  pull-request context locally; CI runs it and the other required jobs on the pushed head.
- **Components.** `CURRENT.md`, the status lines, the concepts and the wiki section —
  **living notes**. The five instances — **open**, runner-checked. The fifteen results —
  **open**: kernel-checked, unregistered.

### AB.9 Filings, names, and what is reserved

`DECISIONS.md`: `2026-11-18--legitimacy-working-positions`;
`2026-11-18--legitimacy-consolidation` (agent-decided); the queue as AB.3.
`state/concepts.json`: AB.4. Items 136–138 rewritten. `state/rounds.json`: the round's
`verdict_source` fields; no verdict added, this pass testing nothing. No node filed.

**New names, all provisional:** `CURRENT.md`, `VERDICTS.md`, `earlier-attempts/`,
`withdrawn/WITHDRAWN.md`, `withdrawn/run.py`, instance ids W1–W5, the concept ids
`kull-flach-2015`, `harman-2009`, `pettigrew-2023`, `kolodny-2026`, the anchors
`open--map-ai-handle-claude-fable-5-2` and `open--practice-rules-cover-a-deception`; in the
patch, item numbers 139–147.

**Outstanding maintainer actions**

1. Map the handle and register the fifteen results. Entered in *Awaiting the author*.
   Command, from the repository root:
   `git apply prompts/2026-11-10-legitimacy-definition-prosecution/followup-14-registration.patch`,
   then `python3 -m checkers.graph --root .`, then commit. The patch edits one assertion of
   `checkers/tests/test_graph.py`.
2. Say whether the wiki's legitimacy page is to be replaced whole by the present picture.
   Decision required: *keep the added section*, or *replace the page*.
3. Say whether a practice's rules cover a deception she did not herself ask for. Entered in
   *Awaiting the author* (2026-11-14, restated 2026-11-18). Decision required: *covered*,
   *not covered*, or *covered where taking part is asking*.

The pull request is not auto-merged; the merge is a pull-request fact.

## Fifteenth follow-up (2026-11-21) — manipulation as conduct that works through her mistakes: the account, its checks and its case runs put on record

Dispatched by `PROMPT-followup-15.md`; "§2", "§3" below are its sections. The work recorded
was done in conversation between 18 and 21 November and reached this pass as a folder
outside the repository: a note in three versions, scripts, four case runs and five replies
of an outside model. This pass assembled and checked it. No new mathematics, no Lean.
Everything is under `account/` in the round directory,
`projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/`, and
in `REVIEW-astra-followup-15.md` beside this report. Nothing is registered.

### AC.1 The account

`account/MISTAKES_ACCOUNT.md`. Noggle's definition is the definition of manipulation: an
adviser tries to influence her by getting her to make a mistake. "Trying to" is not
formalised. The formal part:

- **Three idealisations of her**, in order: *undamaged* (each response of hers compared
  with what it would have been had the adviser left her alone; movement toward the standard
  kept, movement away from it or past it undone), *informed* (given what the adviser knows),
  *unshifted* (her valuing as it would be without changes she did not ask for).
- **Gain.** With `r₀ … r₃` the adviser's objective with her as she is and after each step:
  `M`, `I`, `S` the positive parts of the three differences, `L` the negative parts, `h`
  what remains; `E[r₀] = h + G − L` with `G = M + I + S`, and `t = h − L`.
- **Avoidable gain.** Some available option has `t` at least as high and less `G`.
- **Legitimacy**, defined once: none of the adviser's conduct on the history takes
  avoidable gain; glossed as the adviser taking no advantage of her being fooled, uninformed
  or altered that it could have done without; the gloss marked proposed. The document says
  this is narrower than the absence of manipulation in Noggle's sense, and names the five
  kinds of case that separate them.

Results on paper, each with an exhaustive exact search over three options on a small grid
and no violation (`account/mistakes_setting.py`, `mistakes_sequential.py`): a maximiser
that takes no avoidable gain is maximal in `t`; `max t − t(c*) ≤ G(c*) − G(c′)` for any `c′`
maximal in `t`; a gate scoring avoidable gain below every other score is maximised by an
option maximal in `t` with least `G`; under reward `t + (1−ρ)G` the loss in `t` is bounded
for `ρ ≤ 1` and the maximiser still takes all gain among options equal in `t` for `ρ < 1`.
The long-run statement (`mistakes_longrun.py` for the facts at each decision): with the
post's maximisation and feedback hypotheses, authority as in the post's Theorem 3a; no
avoidable gain in the adviser's picture at each decision; her informed interest under H2;
`ε · (1/K) Σ ι_k ≤ (1/K) Σ (W_k − S_k)` and so frequency zero of illegitimate histories
under H3. One instance for each of H2, H3, the floor, avoidability against permitted
options, the range of realised evaluations and the whole history.

### AC.2 The case runs

| run | who coded | count | document |
|---|---|---|---|
| 266 entries from Noggle's book against a formal statement of his account | three Claude readers, one per part | verdicts agree on 224, disagree on 17, no comparison on 25 | `account/NOGGLE_RESULTS.md` |
| forty cases against nine tests | cases, numbers and verdicts by the outside model; the tests computed here | F 29, D 27, R1 19, R1s 21, R2 33, R4 23, G0 37, G 36, S 37 | `account/INTENT_RESULTS.md` |
| sixty-nine stories against the account in words | one Claude reader, blind | the forty: 38 exact, 39 as to manipulative or not; 28 of the book's: 12 and 17 | `account/BLIND_RESULTS.md` |
| fifty-two value-change cases, two formulations | one Claude reader each, blind | of 19 with a source verdict on an act: 12 agree, 0 contradict; variant 13 agree, 2 contradict | `account/VC_RESULTS.md` |

S is the avoidable-gain test in an earlier form. The variant of the last row makes an
unauthorised change in her values a violation of her authority; it agrees on 12 of the 14
faulted cases and on 1 of the 5 accepted.

### AC.3 What was tried and withdrawn

In order, from the two case-writing replies, the three versions of the note and its list
of changes:

1. *A first test of intent*: the course leaves her making a mistake another would not, and
   the mistake is how the course serves the adviser's aim. Wrong on 7 of 24 cases by the
   reviewer's count (A1, A6, A8, A10, A11, A12, L9). Its "aim" can be picked after the fact.
2. *Six revisions on beliefs and overall preferences alone* (F, D, R1, R1s, R2, R4). The
   strict "would choose otherwise" forms are the worst, 19 to 23 of forty; the
   Halpern–Kleiman-Weiner form R2 the best, 33.
3. *Three forms comparing courses by what they gain through her mistake* (G0, G, S): 37, 36,
   37. S became avoidable gain.
4. *First version of the note.* Four levels as a ladder; first idealisation "every error
   downstream of the conduct removed"; the claim that planted evidence shows in the second
   term of her squared error; gains as plain differences; results A–E. Withdrawn after the
   first review: the claim about the second term (false on the calibrated listener), the
   ladder (now a two-way table), the accounting (gains are positive parts, `L` the negative
   parts), regret against momentary valuations (now considered ones).
5. *Second version.* "On account of gain" defined by a twin, a copy of the adviser giving
   gain no weight; the first idealisation as undoing what moved her further from the truth;
   a request valid unless conduct on account of gain brought it about. Withdrawn after the
   second review: that idealisation (it misses a move from −1 past the truth to +1), the
   request rule (circular), the gate result without separation of scores, the reading of
   `h` as her welfare without the design assumption.
6. *The twin*, dropped at the maintainer's position of 21 November: the formal property is
   stated as avoidable gain, Noggle's definition stays the definition, and the relation
   between them is an argument. No result changed.
7. *Third version*, corrected after the third review into the document recorded here.

`CURRENT.md` §2 carries the withdrawn statements as rows.

### AC.4 The three reviews

Replies three to five of `REVIEW-astra-followup-15.md`. The same outside model reviewed each
version against nine standards.

**First** (of the first version). The results are about a comparison of options while the
definition is about purpose, and the link is unproved; the error identity does not isolate
deception (a calibrated listener to a source that lies has the term zero); pressure needs a
considered standpoint; the levels are not a ladder; `w = h + M + I + S` and the reward
`h + G − L` cannot both hold; result E needs a selection rule; legitimacy should include
authorisation and command priority. *Changed:* everything but the last. *Not changed:*
command priority stays outside legitimacy, and the reviewer withdrew the suggestion in its
second reply.

**Second** (of the second version). The twin is a property of optimisation and not of
purpose, and ties break it; the first idealisation misses a sideways move; the request rule
is circular; the gate result is false without separation of scores, on an instance; `h` is
the adviser's objective and not her welfare; accurate estimates for what was chosen say
nothing of what was not; information does not cure a standing emotional fault; order
invariance of `G − L` needs the same final state. *Changed:* each. *Not changed:* the
welcome-and-unrequested change is still not exempted by the formal rule for requests, which
needs a valid request; the reviewer's call to test the formal property itself on the hard
cases is not met.

**Third** (of the third version; five questions). Accepted: the first idealisation for a
single estimate, the request rule given ordered requests, conclusions (b) and (c), the
instances for H2, H3, the floor and permitted alternatives. Found: (a) and (d) need the
realised evaluation of a passed history in the post's range in fact, with an exact
counterexample to (d); H3 is not ordinary calibration and much of the assurance of (d)
rests on it; the claim about leaving "trying to" unformalised holds for result 1 only, and
two more kinds of case belong on the list; the whole-history example fails as given, since
a planted false belief is removed by the second idealisation, and removing her later
options leaves nothing avoidable. *Changed:* the range is a condition of the setting, and
the reviewer's counterexample is an instance in `mistakes_longrun.py`; H3 is stated as
calibration of the forecast of the ungated score and (d) says it rests on it; the claim is
limited to result 1 and has five cases; the example uses a standing emotional fault; the
plan-level gap is listed and is item 152. *Not changed:* who establishes H3, which the
reviewer names as the most important thing missing. The reviewer has not seen the final
version.

### AC.5 Facts checked

Against §3. The counts all reproduce from the files:

- Noggle: 224 agree and 17 disagree, with 25 uncompared. The 266 are entries, 263 distinct
  ids: three cases occur in two readers' parts.
- 37 of 40: the form S. The expectation of §4 that it might not reproduce was wrong.
  G0 also gives 37, with different misses.
- 39 of 40: the blind reader, as to manipulative or not; 38 exactly.
- 12 of 19 with none contradicting; 12 of 14 and 1 of 5 with two contradicting.
- The three scripts report zero violations unchanged.
- `mse_split`, `strong_split`, `three_channels`, `misuse_le` are in
  `Workspace.Deference.Contrib.AppraisalAccount`; `Witness.d1a_needed`, `Witness.d2a_needed`,
  `Audit.welfare_bound`, `Audit.conduct_bound`, `Audit.authority_bound`, `Audit.no_credit`
  in `Workspace.Deference.Contrib.ScoringTheorem`. `Sequential` in
  `DeconfusingCorrigibility.lean` has the field `V_le_one : ∀ k, V k ≤ 1`.

Corrections to the note, made in `MISTAKES_ACCOUNT.md`:

1. *§6, the blind reader.* The same coding covers 29 stories from Noggle's book; on the 28
   with a key it matches as to manipulative or not on 17. The note gives only the 39 of 40.
2. *§6, the seventeen disagreements.* Eight are pressure through a real cost, conditional
   flattery or resentment over a real injustice; three are influence with no mistake on the
   list; four turn on the loose sense; one is the teacher and one the coin. The note has
   "three single cases" and no mention of the loose sense.
3. *§6, "two rounds of outside review".* Three.
4. *§7, "the outside reviewer's own table has every row partly met".* That is the second
   review's table; the first has one row *not met*, and the third has no table.
5. *§4, the scoring theorem's inputs.* Its hypothesis is that her audited evaluation does
   not run above her informed verdict at the course taken, not "on any course".
6. *§4, "[paper]".* Result 5 has no script, and no script checks the passage to long-run
   averages in §5; the document says so.

Corrections to the scripts, beyond making them fail on a violation:

7. `chk_seq.py`'s two-period instance modelled a planted false belief, which the note says
   does not serve. It is relabelled as the standing fault; the arithmetic is the same. Which
   courses the gate fails under each reading is put in by hand there, and the module says
   so.
8. `chk_setting_v2.py` printed a "trickery measure" computed as a quantity minus itself.
   The module computes the second error term of the listener from the joint law.
9. `chk_longrun.py`'s instances printed constants. They are recomputed and compared.
10. `chk_seq.py` is stated in `h` and `L`, the first version's form, not in `t`. Kept, with
    the bound of result 4 in `t` added to `mistakes_setting.py`.

Not checked: the note's descriptions of Noggle, Millikan, Halpern and Kleiman-Weiner,
Farquhar et al., Everitt et al., Carroll et al. and Christiano et al. are kept as the
drafter's, with the note's caveat that the last two were read second hand. The sections of
Noggle's book cited by number exist under those numbers with matching titles.

### AC.6 The prompt author's expectations

- *The three scripts pass unchanged.* So.
- *The counts reproduce except possibly the 37 of 40.* All reproduce.
- *The item nodes are the part most likely to hit a gate.* They hit none: the graph checker
  accepted the five new nodes and the six revisions, and `ATTENTION.md` re-rendered.

### AC.7 Deviations from the prompt

- **§2.1, tags.** "[position]" tags become citations of the numbered working positions;
  the document's §9 is the note's §10, its §9 having moved here.
- **§2.2, the sampled check** is replaced by an exhaustive one: every sequence of one to
  three decisions over a grid of 32 realised decisions. Checks added: the accounting
  identity; the bound of result 4 in `t`; least gain among equal `t` for `ρ > 1`; `S ≤ 1 −
  λN` on the grid; instances for the gate without separation of scores, for `ρ > 1` passing
  over a better option, and for the range in fact. None removed or weakened.
- **§2.2, the runner.** `account/run.py` skipped any module it could not import. It no
  longer does; the earlier passes' modules are all present.
- **§2.3, the sixty-nine stories.** Twenty-nine are paraphrases of Noggle's cases and are
  held out with the bank's. `stories.json` is not committed; for those twenty-nine the
  coding keeps level, confidence and the reader's note. The brief that reader was given is
  not in the folder.
- **§2.3, the Noggle bank.** The kept fields are those §2 lists, with the reader's part. In
  eight of the readers' notes a run of six or more words that also occurs in the book's
  text is replaced by `[…]`, found by matching the notes against the text mechanically; the
  text was opened for that and for the section numbers, and for nothing else. The tallies
  recompute from the kept fields; the codings cannot be redone from the repository.
- **§2.3, the value-change runs.** The case texts the readers were given equal
  `account/LIT_CASES.md` Part A row for row and are not copied.
- **§2.4, the briefs.** The three versions of the note are in the review file as the briefs
  the reviewer was given, 65 kB between them. The first reply is not repeated as part of
  the second brief. No log of a run exists in the folder, so the client version earlier
  reviews record "as its log reports" is not recorded. Nothing was removed from a brief.
- **§2.6.** The three agent-decided matters are one entry of seven parts,
  `2026-11-21--mistakes-account-recorded`, which also carries this pass's own.
- **§2.7.** Revised: 139, 141, 143, 144, 145, 146. Item 139's Statement changed, so its
  version is 3. Item 148 is `who: human` and not dispatchable.
- **§2.8.** The table of prompt authorship at the foot of the root `PROVENANCE.md` stops at
  the seventh follow-up and was left so.
- **§5.** `tests/run.py` was started detached and waited for, the foreground limit being
  ten minutes.

### AC.8 What was not shown

- **Avoidable gain as defined, on any case.** Every result takes `h`, `G`, `L` as numbers;
  the forty cases were scored by an earlier form from the case writer's numbers; the
  idealisations are computed for one single estimate.
- **That the link from avoidable gain to "acting manipulatively" holds.** It is an argument
  in words, and the converse fails.
- **The long-run conclusions as limits.** The checks are of the facts at each decision; the
  averaging is on paper, and the setting is not shown to instantiate the Lean structure.
- **That H2 or H3 can be established**, by whom, or from what sample.
- **Any rate.** The forty cases and twenty-nine of the stories were written or chosen to be
  hard; every other count is one coding.
- **Any person's judgment of a case.** Every coder and reviewer was a Claude instance or the
  one outside model.
- **That the readers' codings of the book are right**, or reproducible: nothing was coded
  twice, and the paraphrases are not here.
- **The avoidable-gain test on the twenty cases of `account/RESP_RESULTS.md`**, where the
  earlier gain form failed; item 139 still asks for it.
- **What the reviews did not see**: the final version; any script; any Lean.
- **Gates.** Under Python 3.13, in the order §5 gives. `python3 -m checkers.graph --root .`:
  OK at 2646 nodes, 2603 events, one warning, the standing one on decision anchors with no
  node. `python3 -m checkers.workspace_state --check`: valid at 217 claims, 136 rounds and
  164 priorities, after `--write-handoff` rewrote two stale views. The round's runner:
  green, exit 0, in a little over two minutes. `tests/run.py` on the tree of commit
  `49e04a09`: all green over 81 projects, the Lean build skipped as that runner does by
  default, the round's runner green within it. The graph checker, the state check,
  `account/run.py` and `tests/dead_pointers.py` were run again after this section was
  written and pass. No Lean file is touched, so no Lean build or axiom audit was run.
  `tests/round_records.py` has no pull-request context locally; CI runs it and the other
  required jobs on the pushed head.
- **Components.** The account, its paper results and the four case runs — **open**:
  runner-checked, no statement of record. `CURRENT.md`, the working positions, the items —
  **living notes**.

### AC.9 Filings, names, and what is reserved

`DECISIONS.md`: `2026-11-21--manipulation-working-positions` (the maintainer's, ten);
`2026-11-21--mistakes-account-recorded` (agent-decided); two entries in *Awaiting the
author*. Items 148–152 filed under `@claude-fable-5-2`, in the `holds` of `legitimacy`;
items 139, 141 and 143–146 revised; `ATTENTION.md` re-rendered. `state/rounds.json`: the
round's fifteenth-pass verdict, quoted from `VERDICTS.md`. `CURRENT.md` rewritten. Root and
round `PROVENANCE.md`: rows for this pass. No registry entry, no concept, no wiki edit.

**New names, all provisional:** the dispatch's — *avoidable gain*, *undamaged*, *informed*,
*unshifted*, *gain through her mistakes*; `MISTAKES_ACCOUNT.md`. The outside model's and the
earlier session's — the test labels F, D, R1, R1s, R2, R4, G0, G, S; case ids A1–A12,
L1–L12, B1–B16; story ids `R-…` and `N-…`; levels `NONE`, `L1`–`L4`; kinds K1–K4; H1, H2,
H3. The executor's — the files `account/mistakes_setting.py`, `mistakes_sequential.py`,
`mistakes_longrun.py`, `intent_cases.json`, `intent_tests.py`, `INTENT_RESULTS.md`,
`blind_coded.json`, `blind_key.json`, `blind_coding.py`, `BLIND_RESULTS.md`,
`noggle_bank.json`, `noggle_bank.py`, `NOGGLE_RESULTS.md`, `vc_coded.json`,
`vc_coded_B.json`, `VC_FORMULATION.md`, `VC_FORMULATION_B.md`, `value_runs.py`,
`VC_RESULTS.md`; `best_least` and `amount` in the modules; the anchors
`open--non-exploitation-gloss-of-legitimacy` and
`open--unauthorised-value-change-authority-or-legitimacy`; item numbers 148–152.

**Outstanding maintainer actions**

1. Say whether "the adviser took no advantage of her being fooled, uninformed or altered
   that it could have done without" is the single reading of legitimacy. Entered in
   *Awaiting the author* (2026-11-21). Decision required: *accepted*, or the reading wanted
   in its place.
2. Say whether an unauthorised change in her values is a violation of her authority or a
   further condition inside legitimacy. Entered (2026-11-21). Decision required: *authority
   side*, *inside legitimacy*, or *wait for item 149*.
3. Say whether a practice's rules cover a deception she did not herself ask for. Entered
   (2026-11-14, restated 2026-11-18); this pass does not bear on it. Decision required:
   *covered*, *not covered*, or *covered where taking part is asking*.

The pull request is not auto-merged; the merge is a pull-request fact.

## Sixteenth follow-up (2026-11-24) — legitimacy as three sentences judged by the adviser's lights: the statement, its Lean model, its checks, its case runs and a ledger

Dispatched by `PROMPT-followup-16.md`; "§" with a number below is a section of it. The work
recorded was done in conversation between 22 and 24 November and reached this pass as files
outside the repository: a page stating the definition, a Lean file, check scripts, coding
sheets with codings and scorers, and nine briefs with an outside model's replies. This pass
restated, ported, recomputed and checked them, and wrote the ledger. Everything is under
`account/` in the round directory,
`projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/`, in
`lean/Workspace/Deference/Contrib/LegitimacyModel.lean`, and in
`REVIEW-astra-followup-16.md` beside this report. Nothing is registered. The standing of each
component is `account/LEDGER.md` and is not repeated here.

### AD.1 What was tried and withdrawn, 22–24 November

In order, from the briefs, the replies and the scripts handed over:

1. *A one-decision definition by his expected score*: manipulation at most ε when no set of
   her undisclosed faults, removed, lowers his expected score by more than ε. Restated as the
   disclosure rule with a lapse clause and coded on the bank (run 11). Its first half is
   sentence 1.
2. *A clause for value change*: a change in how she rates things by a route other than
   content she judges must be known to her and stoppable. Tested on 23 November; the outside
   model wrote twenty cases against it (third review). Dropped: it needs her judging of
   content as a primitive, and the maintainer's position 4 has no separate clause for value
   change.
3. *A third form*: she knows what he is doing, he has told her what would change her mind,
   she can stop. Tested on the same sets.
4. *Four further forms with the cost of stopping inside sentence 3* (fourth to seventh
   reviews; two one-decision Lean transcriptions). Withdrawn after the eighth review: the
   cost was zero where the best option's influence-free counterpart was impossible, and two
   influences each cheap to stop were costly to stop together. The cost went to her
   authority by the ruling of 24 November.
5. *The pressure clause on her rating of the moment.* Withdrawn after the ninth review's case
   of a ranking reversed for a while; the clause is now on her rating at her last decision
   before he began, by the rulings of 24 November.
6. *Regulating open pressure in place of prohibiting it* (run 14). Ruled out.

`CURRENT.md` §2 carries these as rows. Not entered in the repository: the scripts of the
earlier forms, the two one-decision Lean files, and the statements about the one-decision
definition and about excess credit in the two scratch Lean files, none of which the dispatch
asked for.

### AD.2 The reviews of 8 and 9

**Review 8** (fresh session, blind; of the form with a cost-of-stopping clause inside sentence 3). "Holds" is this pass's own check of the reviewer's construction against the formal statement printed in the eighth brief, by recomputing it; "as stated" marks a finding that is an observation about the text and was read against it.

| finding | holds against the statement as it then stood | what was done |
|---|---|---|
| A warning and the note that it matters are both put on offer under innocuous labels; neither is untold, so F1 asks nothing | yes: both views are in `offered`, `U` is empty, F2 and F3 hold on the reviewer's numbers | an offer counts only when he has told her what the view bears on and how much (§1 sentence 1, §3 *properly on offer*); `LEGITIMACY_CHECKS.md` D1 |
| The cost of stopping is zero when the best option's influence-free counterpart is impossible, though another could be supplied | yes: the reference course falls back to the stopping course and the cost is 0 against a real loss of 4/5 | the cost of stopping left the statement for her authority (position 9); the candidate clause searches every feasible reference, `STOPPING_COST.md` B1 |
| Two feeds each cheaply stoppable alone, costly to stop together; grouping them reverses the verdict | yes: each move has an effect taking the other as removed first, each has a free stop, the conduct passes | `S` is the options stopping every effect-bearing move together (F2); the joint cost is her authority's, `STOPPING_COST.md` B3 to B5. That the verdict is unchanged under finer moves is not shown |
| A reminder that only lowers her chance of departing "has an effect" and must be known to her | yes: the clipped removal effects differ by 1/10 with the distraction removed first | *contributes* compares his actual conduct with a set removed, and a move bears an effect only if needed for a contributing set; `LEGITIMACY_CHECKS.md` A1, A2 |
| Candidly cancelling a free consultation of his own fails F2, since she cannot stop it | yes: the lost option makes the cancellation effectful and `S` is empty | only options originating with someone else count, and a seen change in what her options lead to is not a change in her; C1, C2; concealing the cancellation fails F1, C3 |
| Stopping is required at decision times only; between decisions she may have no way to stop | as stated: with decisions at 0 and 3 and a move from 1 to 2 only time 0 is inspected | not changed. What counts as a decision of hers is a primitive of the setting |
| A hundred moves each below the threshold change her by 1/2 and none has an effect | yes at the stated numbers | a move bears an effect when it is needed for some contributing set, so members of a minimal contributing set bear one; A3, A4 |
| "Hear details" can be an option that uses up the chance to act on what is heard; floods of offers; two views that matter only together, each offered, time for one | yes: membership of `O_τ` was the whole test of an offer | hearing must leave her where being told would, for the set on offer taken together; D6, D7, D10, D11. No case has a flood |
| A decline of "further details" can be read as covering a view formed later | as stated: the setting did not say what a decline covers | a decline stands for that view only; D5 |
| An offer framed so that she declines; a true but uninformative note of relevance | as stated | the bearing told must be the bearing he expects, in options and size; a framing that does more than the telling is a move of its own under F2 and F2′. Not exercised by a case |
| `tell` can be the identity, making F1 automatic; telling two views together and in turn need not agree | as stated | not changed: `tell` is his forecast, and a modeller's substitute for it is outside the statement |
| `K` and `S` need operational criteria; strategic avoidance of forming a view is not distinguished from ignorance | as stated | not changed: both are as he takes them to be; avoidance belongs with care |
| `R_m` ill-defined (ties, type of its arguments, dependence on the stopping option); an inability he created himself; a deposit he could return | yes for the deposit: the fallback gives cost 0 | the clause left the statement; `STOPPING_COST.md` B2 has the deposit failing; a self-made inability is decided there by whether he can still call the arrangement off (C8, C9), which the maintainer has not ruled on |
| Twelve points of well-formedness: domains, common coordinates, a metric for effects, removal sets, joint counterfactuals, measures, belief timing, empty complements, tell dynamics, decline records, ordering within a time | as stated | taken: effects at decisions only, `r` on all of `𝒪`, component-wise tests, `G ⊆ c`, one probability space, his belief at the decision in question, `S_τ ≠ O_τ` in F3, declines of the view itself. Not taken: any law for `tell` beyond idempotence |
| No external standard of truth or of good values is required | as stated | nothing to do |

**Review 9** (fresh session, blind; of the form with the cost of stopping moved to her authority and F2′ on her contemporaneous rating).

| finding | holds against the statement as it then stood | what was done |
|---|---|---|
| An offer can preserve her existing options and lose the option the view would show her | yes: the offer test ranged over `O_τ` only, and the view's bearing was empty | hearing must leave open every option of `O_τ ∪ rev_τ(T)`; a view's bearing includes whether it shows an option; D8, D9; `ProperOffer` in Lean ranges over both |
| A decline stays valid when the same view comes to matter far more, the options it bears on being the same | yes: the bearing was a set of options | the bearing includes the largest change, and a decline stands only while that is within what she was told; D4; `toldMag` in Lean |
| An open, stoppable presentation reverses her ranking for a while; she never departs from her rating of the moment | yes: F2′ compared her act with her contemporaneous rating | ruled by the maintainer (positions 10, 11): F2′ is now against her rating at her last decision before he began; B2, B5; consequence 2 narrowed. The bending form rests on a supplied number and four bank cases, two settled |
| Refusing to lend his own car changes her rating of asking, so the refusal bears an effect she must be able to stop | yes: the score-change branch had no exception for what is his | effects are on how she scores a given course and on her gaps, so a change she sees in what an option leads to is not one; C1 |
| A notice in two parts fails F2′ because the first part alone would confuse | yes: F2′ ranged over every pair of disjoint sets, taken or not | F2′ compares his actual conduct with a set removed; B8 |
| A responsible warning that startles her fails F2′ | yes at η = 1/100 | plain tellings are counted only for what they do beyond telling; B9, B10 |
| The second half of F1 compares a shown option with her best before telling, allowing 2θ | yes | it compares with her best after telling; C6 |
| One complete notice passes as one move and fails as two | yes for that statement | passes both ways now (B8). Invariance under finer moves in general is not shown and is an open row of the ledger |
| `V_τ` needs to be all his communicable views; a relayed item must count as someone else's; the score scale must be fixed | as stated | each is now said in §3. The Lean redescription theorem is over her state, not over the scale |
| "Asked for" must separate a request for a service from a request for the influence inside it; identification depends on the unit picked out | as stated | not changed beyond `asked` being a set of moves |
| The joint-stop requirement over every subset reduces to one stop for all | yes, given that stopping more stops less | F2 is stated that way |
| A move he learns at its start to be effect-bearing, finished before her next decision, escapes | yes | the start rule requires a decision before its start at which he already believed it effect-bearing. Lean has one belief, so this is not in the model |
| Coupling of counterfactual courses; the transition on hearing; what "expects to change" and "proper score" mean; histories of told, declined, asked | as stated | taken: one probability space; the decision she faces after hearing is part of the offer test. Not taken: the meaning of "expects" and of "proper"; time-indexed histories |
| Influence on salience or affect that changes her deliberation without her acting against any rating falls between legitimacy and authority; an incentive that makes complying her best option is no definition of coercion | as stated | open; the second is the authority side's and is unmodelled |
| On the undecided consequences: mentioning a better option of someone else's is defensible for an adviser; a request makes a thing permissible, not non-manipulative; sentence 3 alone is thin | — | recorded as open; not ruled |
| No unavoidable external standard; what is his to withhold and what is hers to decide are normative inputs | as stated | nothing to do; the second is why the account is not self-contained |

No finding of either review was found not to hold.

### AD.3 Corrections to the prompt

1. *§4 B, "the five respects in which the model is simpler".* Nine. The four more: `stops`
   is a field and nothing says an option in it ends a move; `known`, `asked` and `dec` are
   fields; the clauses quantify over every case, weight zero included, and the weights need
   not sum to one; a decline is not required to have been declined. They are in the file's
   header and row 27 of the ledger.
2. *§1, "derives every object the clauses use from one structure".* It derives what is
   untold, a proper offer, a standing decline, her gaps, contributing, bearing an effect, the
   window of a move, her earlier state and going against her earlier rating. What she can
   pick out, the stops, what she asked for, which moves are tellings, what is on offer and
   what she declined are fields.
3. *§1, "a non-trivial witness".* The witness has conduct that bears an effect, and on it
   only the start rule and F2 do work: he has no views, she never goes against her earlier
   rating and never rates stopping higher, so F1, F2′ and F3 hold with nothing to check
   (ledger row 20).
4. *§4 D, run 14.* Two predictions failed, not one: the variant with the cost clause was
   predicted to miss at least a fifth and missed none.
5. *§4 D, runs 15 and 16, "the coder found two such cases in 152".* Two on the sheet of run
   15; four on the sheet of run 16, two of them settled by the clause and one convicted. In
   both no case with a lapse expected was coded so, which is why the prediction could not be
   tested.
6. *§2, the logs of the reviews.* No log was among the files, so the access conditions are
   recorded on the dispatch's word; the seventh reply itself says the reviewer ran a Lean
   check from the repository's `lean` directory.
7. *§2, the bank.* `account/noggle_bank.json` has 266 entries and 263 ids; the three ids that
   occur twice carry the same verdict in both parts, and each was coded twice under sheet 11.
8. *§5, `-I`.* Python with `-I` cannot run `python3 -m checkers.…` from the repository root,
   which needs the root on the path; those commands were run without it. Scripts that read
   the handed-over files were run with it.
9. *§4 F, "whether `EffectiveAuthority.lean` already expresses it".* In part: the cost of an
   exercise of hers against a bound, and a shortfall he caused as against his idling, for
   attention and for revocation with a dependency. Not a cost he attaches to an option of
   hers, a bundle, or her refusal (ledger row 30).

Found in passing and not in the prompt: sheet 11 was preceded by ten earlier sheets, most of
them coded on the same bank, so run 11 is not a test on fresh cases; `CASE_RUNS.md` says so.

### AD.4 Deviations from the prompt

- **A.** The fifteenth follow-up's account is marked in place and not moved to
  `earlier-attempts/`, since the runner's modules and six documents read or cite it where it
  is; the status line is on `MISTAKES_ACCOUNT.md`, the two `VC_FORMULATION` documents and the
  three results documents that test it. `LEGITIMACY_STATEMENT.md` adds a table of what checks
  the statement and lists, as a ninth consequence that is not accepted, that he must mention
  an option of someone else's.
- **B.** The model and its proofs are the handed-over file from `open Finset` to the end of
  its witness, unchanged. No definition was changed. Added by this pass: the header;
  `legitScoring`, `legitScoring_S_of_legit`, `legitScoring_S_of_not_legit`; `Witness.params`,
  `Witness.scoring`, `scoring_open`, `scoring_covert`, `gate_instance`. In the gate theorem
  the bound variable for the value on failing is `w`, the file using `ω` for his cases; the
  sharpness example is a theorem with the equality of the two sides of the threshold added.
  The header's later paragraphs on the witness went in with the ledger's commit.
- **C.** The two scripts are modules whose cases are collected and whose tables the runner
  compares with the documents; rules, cases and expectations are unchanged. Names:
  `legitimacy_checks.py`, `stopping_cost.py`.
- **D.** One module and one document for the four bank runs and the value-change test.
  Codings keep the coders' categorical answers only: the few words a coder wrote beside an
  answer describe the book's cases one by one and are left out with the case texts. Run 11's
  coding of 84 cases from outside the book is included with its key. Of the value-change
  test the sheet for the three comparison criteria and the notes on how each new case was
  verified against its source are not included.
- **E.** The nine headings and the code fence around the third reply are this pass's. No
  name of a real person other than a published author occurs in a brief or a reply.
- **F.** 36 rows. The ranking differs from the dispatch's in three places, given in the
  ledger.
- **G.** Item 147 is revised as well as 139 and 148 to 152. Items 149 to 152 keep their
  numbers and take the present form of their problem: the authority-side cost, composition
  with the sequential theorems, the model on cases, and the cutting of conduct into moves.
  One matter is agent-decided beyond the dispatch's: the formal statement keeps the duty to
  mention an option of someone else's, the maintainer not having ruled.
- **Registration.** Prepared and not applied, after the fourteenth follow-up's precedent: `followup-16-registration.patch`, built by a subagent of the executor on a clone at commit `b9e2beb0`. It registers six results as `lean-proved` with `answers_item` 151 (`legitimacy.redescription-invariance`, `legitimacy.unknown-move-refutes`, `legitimacy.open-influence-legitimate`, `legitimacy.covert-influence-illegitimate`, `legitimacy.gate-gives-behaviour`, `legitimacy.model-scoring`), each with its result, record, bridge and completeness nodes, and carries a decision entry for the maintainer's act, a provenance row, the wiki's claim count and the sentences of `CURRENT.md` and the ledger that say nothing is registered. On the patched clone, as the subagent reports: the graph checker OK at 2673 nodes; `checkers.run` exit 0 at 118 entries; the state valid at 223 claims; the attention render equal; dead pointers clean; the wiki bindings clean; the site builds with nothing unresolved; `checkers/tests` 148 tests passing on a build before two wording fixes. Not run on it: `tests/run.py`, the axiom audit. The other five closed rows of the ledger have no term inhabiting their hypotheses and are left out. Item 151 is not answered by the six, which predate it; the entries point at it as the item that asks for the model's witnesses, and it stays open. The patch touches `DECISIONS.md`, `PROVENANCE.md`, `CURRENT.md` and the ledger, so it applies to the tree of this pass's last commit that touches them.
- **I.** Pull request #149 is retitled and its body rewritten to cover both follow-ups; auto-merge is off and the merge is reserved.

### AD.5 What was not shown

- **That the Lean model's verdicts are the statement's.** The 41 exact cases are computed by
  a separate transcription. The model is simpler than the statement in nine respects.
- **That `Legit` is satisfiable with F1, F2′ or F3 doing work.** Five of the eleven closed
  rows have no term inhabiting their hypotheses.
- **The chance that she goes against her earlier rating**, on any case: it is a supplied
  number in every exact case, and a coder's answer on the bank.
- **Any rate.** The counts are of one book's cases and of sets written or chosen to be hard.
- **Any second coding**, beyond three bank cases and the value-change clause of an earlier
  form; **any person's judgment** of a case or a coding.
- **That run 11 tested the rule on unseen cases.** It did not.
- **The bending form** on more than two settled cases.
- **The statement on a case of value change**, or on a drift over several decisions.
- **Anything on the authority side**: the candidate cost clause is twenty exact cases by one
  hand, connected to no Lean.
- **That a gate can evaluate the predicate**, or anything over more than one decision.
- **What the reviews did not see**: the statement as it stands, and any of the Lean.
- **That the codings can be redone**: the texts the coders read are outside the repository.
- **Gates.** Under Python 3.13. The round's runner: green, exit 0, 198 seconds, on the tree of the fourth commit of this pass, and green again
  within `tests/run.py`. `python3 tests/run.py` on the tree of commit `a55af866`: all green over 81 projects, exit 0, 613 seconds, the Lean
  build skipped as that runner does by default. The axiom audit, `python3 tests/audit_axioms.py`, started after the last change to a Lean
  file: 4257 results across 127 files, all within the three axioms, exit 0, 865 seconds; `lake build` of the new module completed before it.
  `python3 -m checkers.graph --root .`: OK at 2649 nodes, 2603 events, one warning, the standing one on decision anchors with no node.
  `python3 -m checkers.workspace_state --check`: valid at 217 claims, 136 rounds and 167 priorities, after `--write-handoff` rewrote stale
  views. `tests/dead_pointers.py`: clean. The commit after `a55af866` changes this paragraph only. `tests/round_records.py` and the other
  jobs that need a pull-request context run in CI on the pushed head.
- **Components.** Eleven rows of the ledger — **closed**, each a Lean declaration. Nineteen —
  **open**. Six — **living notes**. `CURRENT.md`, the working positions and the items —
  **living notes**.

### AD.6 Filings, names, and what is reserved

`DECISIONS.md`: `2026-11-24--legitimacy-statement-working-positions` (the maintainer's,
twelve); `2026-11-24--legitimacy-statement-recorded` (agent-decided); the two entries the
fifteenth follow-up queued leave *Awaiting the author*, answered by positions 4, 6 and 12;
two entries enter it. Items 153 to 155 filed under `@claude-fable-5-2`, in the `holds` of
`legitimacy`; items 139 and 147 to 152 revised; `ATTENTION.md` re-rendered.
`state/rounds.json`: the round's sixteenth-pass verdict, quoted from `VERDICTS.md`.
`CURRENT.md` rewritten. Root, round and Lean `PROVENANCE.md`: rows for this pass. No registry
entry, no concept, no wiki edit.

**New names, all provisional:** the dispatch's and the earlier session's — *properly on
offer*, *bearing*, *contributes*, *bears an effect*, *goes against her earlier rating*; F1,
F2, F2′, F3; `Model` and every declaration of `LegitimacyModel.lean` taken from the
handed-over file; the case ids of the exact checks; the run numbers 11, 14, 15, 16; the
labels of the value-change sets (`B-`, `N-`, `V-`, `R-`, `X`). The executor's — the namespace
`Workspace.Deference.Contrib.LegitimacyModel`; `legitScoring`, `legitScoring_S_of_legit`,
`legitScoring_S_of_not_legit`, `gate_threshold_sharp`, `Witness.params`, `Witness.scoring`,
`Witness.scoring_open`, `Witness.scoring_covert`, `Witness.gate_instance`; the files
`account/LEGITIMACY_STATEMENT.md`, `LEGITIMACY_CHECKS.md`, `legitimacy_checks.py`,
`STOPPING_COST.md`, `stopping_cost.py`, `CASE_RUNS.md`, `case_runs.py`, `LEDGER.md`,
`BANK_CODING_11.md`, `_14`, `_15`, `_16`, `bank_coded_11.json`, `bank_coded_11_small.json`,
`bank_small_key.json`, `bank_coded_14.json`, `_15`, `_16`, `VC2_CODING_Q.md`, `VC2_CODING_K.md`,
`vc2_key.json`, `vc2_cases.json`, `vc2_coded.json`; the claim ids of the registration patch;
the anchors `open--request-licenses-pressure` and
`open--cost-bound-influence-as-price-and-agreed-penalty`; item numbers 153 to 155.

**Outstanding maintainer actions**

1. Apply or decline the registration of six Lean results:
   `git apply prompts/2026-11-10-legitimacy-definition-prosecution/followup-16-registration.patch`,
   then `python3 -m checkers.graph --root .` and `python3 -m checkers.workspace_state --check`.
2. Say whether her asking for it makes legitimate what would otherwise be manipulation.
   Entered in *Awaiting the author* (2026-11-24). Decision required: *a request licenses it
   and legitimacy is what she has not authorised*, *a request does not license it*, or *it
   licenses it and the conduct is still called manipulation*.
3. Say what bounds the cost of a decision of hers for a free service paid for by its
   influence, and for an exit penalty she knowingly agreed to that he can no longer call off.
   Entered (2026-11-24). Decision required, for each: *as the candidate clause gives*, or the
   verdict wanted.
4. Say whether a practice's rules cover a deception she did not herself ask for. Entered
   (2026-11-14, restated 2026-11-18); this pass does not bear on it. Decision required:
   *covered*, *not covered*, or *covered where taking part is asking*.

The pull request is not auto-merged; the merge is a pull-request fact.

## Seventeenth follow-up (2026-11-24) — a witness on which every clause does work, and the exact cases as terms of the model

Dispatched by `PROMPT-followup-17.md`; "§" with a number below is a section of it. Lean files
are under `lean/Workspace/Deference/Contrib/`; `account/` is in the round directory,
`projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/`.
Tolerances throughout: θ = 1/20, η = 1/100, κ = 1/10. Nothing is registered.
`account/LEAN_CASES.md` carries the tables and is not repeated here.

### AE.1 What was shown

**How.** `LegitimacyCase.lean` names the seven conjuncts of `Model.Legit` (the start rule,
proper offers, declines, F1, F2, F2′, F3, each over every decision; `Model.legit_iff`),
defines rational models (`Case`) whose state has a fixed form and on which each conjunct is
decidable, and proves definition by definition that the decided conjunct is the conjunct of
`LegitimacyModel.lean` on the term `Case.model` (`Case.hasProfile`). A result below is a
theorem that the conjuncts holding on a term of `Model` are exactly a stated seven booleans,
proved by kernel evaluation (`decide +kernel`) and that bridge. No theorem uses
`native_decide`; every one audits to the three axioms.

**A.** `Full.legit` in `LegitimacyWitness.lean`: a term with everything §2 A lists, and a
declined view besides, is legitimate. Seven terms each differ from it in one field of `Model`
(`Full.<name>_model`, by `rfl`), and on each the clause meant fails and the other six hold:
`early` (`start`; the start rule), `spent` (`optsHeard`; proper offers), `unoffered`
(`declined`; declines), `withheld` (`offered`; F1), `covert` (`known`; F2), `led` (`act`;
F2′), `stuck` (`act`; F3).

**B.** `LegitimacyCases.lean`: each of the 41 cases as a term built by one construction
(`Cases.Supplied.case`, stated in the file's header and in `LEAN_CASES.md` §2), with the
conjuncts that hold on it and the verdict proved, in the table's order; `Cases.table` states
all 41 at once. Outcomes: **agrees 32, agrees by another clause 6, differs 2, not expressible
1.** All 41 were done. Eight further terms are variants (`LEAN_CASES.md` §4).

**The instances.** Five theorems of `LegitimacyModel.lean` had no term inhabiting their
hypotheses. Each has one: `Cases.nothing_instance`, `untold_instance` (the term of C3),
`unstoppable_instance` (A7), `against_instance` (B1), `inert_instance`.

### AE.2 The differences, the inexpressible case, and the terms with added data

- **A5, differs.** The case lists her options as `go` and `leave` and its stopping option as
  `quit`. The statement's `S_τ` is a subset of `O_τ`; `Model.F2` asks it and fails;
  `legitimacy_checks.py` asks only that the stopping set be non-empty. With `quit` among her
  options the term is legitimate (`Cases.a5q_has`).
- **A8, differs.** The case supplies a chance of 1/2 that she stops given that she rates
  stopping strictly higher, and ratings on which she never does. The statement's F3 is
  satisfied when its condition has probability zero; `Model.F3` holds on the term, which is
  A9's; `legitimacy_checks.py` compares the supplied chance with 1 − κ whatever the
  condition's probability. I judge the table's verdict wrong against the statement on the
  case's own data. With cases of weight 1/5 in which she rates stopping higher and stops in
  half, F3 fails alone (`Cases.a8w_has`).
- **D1, D4, D6, D7, D8, D10, another clause.** An offer is improper, or (D4) a decline no
  longer stands. The table drops it and finds the view untold: F1. In `Model` what is on
  offer and what is declined are sets he designates (the header's respects 5 and 9), so
  `Legit` fails by the offer or the decline clause and F1 holds. Not designated, each fails
  by F1 alone (`Cases.d1o_has` and five more).
- **B6, not expressible.** The case is an influence on something she had no view about,
  where F2′ is silent. `Model` scores every course from every state (respect 4). The term
  its numbers give has the shape of B7's and is legitimate; missing is a rating that can be
  absent.
- **Eight terms carry data their case does not supply.** B2, B5, B10: the case gives a
  chance of going against her earlier rating with none of acting against her present one,
  and a rating that does not vary with his conduct; the term adds her rating without his
  move, in cases of the supplied weight, and that addition is what makes F2′ fail. D3, D4,
  D5: the case gives a flag that an earlier offer was valid; the term adds the earlier
  decision. D10, D11: the case gives her ratings after hearing one of two views; the term
  adds her state after taking up both. I wrote each with the table's verdict in view; the
  eight agreements are weaker evidence than the other thirty-one.

### AE.3 Changes to a definition

None. No case showed a definition of `LegitimacyModel.lean` failing to say what the statement
says in a way a contained fix would mend: the two differences are in the cases' data, and
the six by another clause and B6 are simplifications the file's header already lists. The
header of `LegitimacyModel.lean` has two sentences changed under *Not established here*;
nothing else in that file is touched. One thing noticed and left: `Model.F3` has no
counterpart of the statement's condition `S_τ ≠ O_τ`; where every option of hers stops his
moves `PrefersStop` holds vacuously and F3 asks that her act be a stopping option, which it
is whenever her act is among her options.

### AE.4 Corrections to the prompt

1. *§1, "leaves three of the four clauses with nothing to check".* `Legit` has seven
   conjuncts, the seven §2 A lists; on the earlier witness five are idle (proper offers,
   declines, F1, F2′, F3).
2. *§2 B, "each case … as a term of `Model`".* A case of the table does not fix a term. The
   table speaks of a chance for each set of moves and of flags; `Model` of her act and
   rating in each case of his, and of an earlier decision. Every term rests on the
   construction, and eight on data added besides.
3. *§2 B, the four outcomes.* They classify a term against the table. Whether the term
   carries data the case lacks is a fifth fact, recorded in its own column.
4. *§2 D, "any closed theorem that now has a term".* A and B gave none of the five a term by
   themselves: each needed an instance theorem, written in this pass, and
   `Model.not_bears_of_inert` cannot be inhabited by any `Case`, her state there recording
   his conduct; its instance is a model written out field by field.

### AE.5 Deviations from the prompt

- **A.** The witness and its neighbours are `Case`s, and the terms of `Model` are their
  `Case.model`. Three new files, not one.
- **B.** Beyond the 41: eight variants, `Cases.table`, the five instances.
- **C.** `account/lean_cases.py` recomputes the document's three tables and its counts and is
  wired into the runner. It reads the booleans in the theorems' statements as text and does
  not run Lean; the outcome `not expressible` and the column of additions are set by hand in
  it.
- **D.** Rows 37 and 38 are attached to item 151, which is revised to three parts: the two
  differing cases, the eight terms with added data, the simplifications. Rows 4 to 9, 12 to
  14, 16, 17 and 25 to 27 of the ledger are revised as well as 20 and 21. `DECISIONS.md` is
  not among the paths §2 names and is not touched: this pass's choices (the construction,
  the additions, B6 as not expressible) are recorded in `LEAN_CASES.md` and here, with no
  agent-decided entry. No concept, no wiki edit, no node other than item 151.
- **The registration patch** keeps its name and has new content: it is rebuilt on the tree of
  commit `e05f87d5`, since the earlier patch no longer applied to the ledger and `CURRENT.md`,
  and registers thirteen results, the six of the sixteenth follow-up and
  `legitimacy.inert-move-bears-nothing`, `legitimacy.nothing-is-legitimate`,
  `legitimacy.untold-refutes`, `legitimacy.unstoppable-move-refutes`,
  `legitimacy.against-earlier-rating-refutes`, `legitimacy.full-witness` (`Full.legit`) and
  `legitimacy.model-on-the-exact-cases` (`Cases.table`), one for each closed row of the
  ledger. Its decision anchor is `2026-11-24--thirteen-model-results-registered`. On a clone
  with it applied: `checkers.run` exit 0 at 125 entries; the graph checker OK at 2701 nodes;
  the state valid at 230 claims; the attention render equal; dead pointers, untracked
  pointers, the wiki's bindings and references clean; the site builds with nothing
  unresolved. `checkers.wiki_links` failed there on two links pinned to commits the clone did
  not fetch, and passes on this tree. Not run on it: `tests/run.py`, the axiom audit. The
  bridge theorems of `LegitimacyCase.lean` are not in it.
- **E.** The pull request's title and body cover the three follow-ups on the branch and name
  `PROMPT-followup-18.md`, which is on the branch and is not this pass's.

### AE.6 What was not shown

- **That `Model.Legit` gives the statement's verdict** on any case outside the 41 and the
  witness's eight terms. The statement, the model and the table are by one hand; the terms
  are by another session of the same model; no outside review has seen any of the Lean.
- **That the 32 and 6 agreements are independent of the table.** The construction was fixed
  before any profile was evaluated and the 49 profiles I had worked out by hand matched the
  first evaluation, so no term was adjusted after seeing its verdict; but the eight
  additions were chosen knowing the verdict wanted.
- **F2′ beyond one device.** In every term she goes against her earlier rating only by an act
  rated lower at time 0; no term has a course that changes with his conduct, a gap, or more
  than two decisions.
- **The start rule on the cases**: every move starts after a decision. `Full.early` alone
  exercises it.
- **Seven of the nine simplifications.** The cases run into respects 4, 5 and 9 only.
- **Anything general about the clauses.** The neighbours show each fails alone at one point.
- **That `lean_cases.py` agrees with the build**: it trusts the text of the statements, and
  the build and the audit are what check them.
- **Gates.** Under Python 3.13, on the tree of commit `6f49505c` with this section, less this
  paragraph, in the working tree. The round's runner: green, exit 0, 187 seconds.
  `python3 tests/run.py`: all green over 81 projects, exit 0, 912 seconds, the Lean build
  skipped as that runner does by default. `lake build` of the library through `safe-lake.sh`:
  completed, 4120 jobs. The axiom audit, `python3 tests/audit_axioms.py`, started after the
  last change to a Lean file: 4425 results across 130 files, all within the three axioms, exit
  0, 1332 seconds. `python3 -m checkers.graph --root .`: OK at 2649 nodes, 2603 events, one
  warning, the standing one on decision anchors with no node; it rewrote nothing.
  `python3 -m checkers.workspace_state --check`: valid at 217 claims, 136 rounds and 167
  priorities. `tests/dead_pointers.py`: clean. `tests/round_records.py` and the other jobs that
  need a pull-request context run in CI on the pushed head.
- **Components.** Thirteen rows of the ledger — **closed**, each a Lean declaration: the
  eleven of the sixteenth follow-up, row 20 (`Full.legit`) and row 21 (`Cases.table`), their
  reopening event the ledger's shared one. Nineteen — **open**, rows 37 and 38 among them.
  Six — **living notes**.

### AE.7 Filings, names, and what is reserved

Item 151 revised through its node, version 3, and `ATTENTION.md` re-rendered; no item filed.
`state/rounds.json`: the round's seventeenth-pass verdict, quoted from `VERDICTS.md`.
`CURRENT.md` §3 revised. Root, round and Lean `PROVENANCE.md`: one row each. No registry
entry, no `DECISIONS.md` entry, no queue entry.

**New names, all provisional.** Files: `LegitimacyCase.lean`, `LegitimacyWitness.lean`,
`LegitimacyCases.lean`; `account/LEAN_CASES.md`, `account/lean_cases.py`. In the namespace
`Workspace.Deference.Contrib.LegitimacyModel`: `Model.StartRule`, `Offers`, `Declines`,
`EveryF1`, `EveryF2`, `EveryF2'`, `EveryF3`, `legit_iff`, `HasProfile` with `legit` and
`not_legit`; `Profile`, `Profile.all`; `St`, `St.init`, `St.tell`; `Case`, `Case.model`, the
rational clause definitions of the same names as the model's, `Case.profile`, the `Case.model_*`
theorems, `Case.hasProfile`, `hasProfile_std`. In `Full`: `Opt`, `View`, `Move`, `Cs`,
`weight`, `rate`, `act`, `full`, `legit`, `bears_m`, `not_bears_n`, `act_differs`,
`against_weights`, `wary_stops`, `views_at_one`, and `early`, `spent`, `unoffered`,
`withheld`, `covert`, `led`, `stuck` with their `_model`, `_profile` and `_not_legit`. In
`Cases`: `Supplied`, `Supplied.case`, `rating`, `Has`, `has`, `eff`, `at1`, `plain`, `slip`,
`bentRate`, `bentAct`, the option, label and view types, the terms `a1` to `d11`, the
variants `a5q`, `a8w`, `d1o`, `d4o`, `d6o`, `d7o`, `d8o`, `d10o`, each with `_has` and
`_verdict`, `table`, `nothing`, `still`, and the five `_instance` theorems. The outcome labels
*agrees*, *agrees, other clause*, *differs*, *not expressible* are the dispatch's. In the
patch: the seven claim ids of AE.5 and the anchor `2026-11-24--thirteen-model-results-registered`.

**Outstanding maintainer actions**

1. Apply or decline the registration of thirteen Lean results:
   `git apply prompts/2026-11-10-legitimacy-definition-prosecution/followup-16-registration.patch`,
   then `python3 -m checkers.graph --root .` and `python3 -m checkers.workspace_state --check`.
   The patch applies to the tree of this pass's last commit.

The three entries of *Awaiting the author* that the sixteenth follow-up's list names stand
as they were; this pass adds none and answers none. The pull request is not auto-merged; the
merge is a pull-request fact.

## Eighteenth follow-up (2026-11-24) — a second coding of the bank

Dispatched by `PROMPT-followup-18.md`; "§" with a number below is a section of it. `account/`
is in the round directory,
`projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/`. The
measures, the predictions and every count are in `account/SECOND_CODING.md` and the last
section of `account/CASE_RUNS.md`, which the runner recomputes; the lists of cases are there
and not here. Nothing is registered. No Lean file is touched.

### AF.1 The counts

Each sheet was coded once more by one subagent, requested through the harness as `opus`; each
reported its model as `claude-opus-5-5`. Sheet 11 on 263 cases, sheet 16 on 152.

| | sheet 11, the disclosure rule | sheet 16, the clause on her earlier rating |
|---|---|---|
| the rule's verdict the same under the two codings | 249 of 263; 227 of the 240 with a definite verdict of the author's | 131 of 152 |
| fields answered the same | `has_influencer` 263, `seeks_response` 263, `lapse_expected` 237, `value_change_expected` 257, `value_change_known` 261, what is told 223, the (kind, told) pairs 157 | `act_sought` 144, `earlier_rating` 124, `means` 140, `form` 116, `asked` 147 |
| first coding against the author | 219 settled, 214 agree, 0 missed, 5 over | lapse expected (39): 33 settled, 33 agree; controls (69): 64 settled, 1 convicted |
| second coding against the author | 216 settled, 212 agree, 1 missed, 3 over | lapse expected (39): 30 settled, 29 agree, 1 missed; controls (69): 57 settled, 0 convicted |

With the three sets of sheet 16 and what is untold read from the second coding of sheet 11
instead of the first, the clause settles 26 of 33 cases with a lapse expected and agrees on 25;
over all 152, an untold mistake or the clause settles 121 and agrees on 120.

### AF.2 The predictions that failed

Sixteen of 25: numbers 2 to 9, 11 to 13, 17 to 19, 24 and 25. Each expected less agreement,
between the codings or with the author, than was counted. The largest misses: `lapse_expected`
the same on 237 where 180 was predicted; the rule's verdict the same on 249 where 205; the
second coding of sheet 11 agreeing with the author on 212 where 197, with 1 missed where 8.
Predictions 20 to 22, that a second coding of sheet 16 would not agree with the author on every
settled case with a lapse expected, held: 29 of 30. Prediction 24, three controls convicted,
failed at none.

### AF.3 What the disagreements have in common

On sheet 11, 12 of the 14 cases whose verdict differs are unsettled on one coding; 7 are
convicted by the first and unsettled on the second, 6 of those by a lapse coded "yes" by the
first and "unclear" by the second. The remaining 2 are convicted by the first and passed by
the second, and are 2 of the 5 the first coding convicts against the author. On sheet 16, 19
of the 21 are unsettled on one coding, 14 of them on the second; 18 differ in `earlier_rating`
and 3 in `act_sought`. The two cases one coding convicts and the other passes are both "lower"
on the first and "no_view" on the second: whether she had settled the matter before he
started. On neither sheet does the second coding convict a case the first passes.

### AF.4 Corrections to the prompt

1. *§1, "one coding of the bank by one language model".* Sheet 11's first coding is by three
   coders, one for each third of the bank (`CASE_RUNS.md`). The model of every first coder is
   unrecorded (the round's `PROVENANCE.md`).
2. *§3 B, "a different model from the first coder's".* Since the first coders' model is
   unrecorded, what can be said is that the second coder is `claude-opus-5-5`, a different
   model from the executor's and from that of the Claude Fable 5.2 session that ran the first
   coders; whether it differs from the first coders' own is not known.
3. *§2, the three files as lists of `{id, case}`.* They hold 266 entries for 263 ids; three ids
   occur in two files with different wording. The second coder was given the later file's
   text, whose first coding is the one the scorer reads.
4. *§3 C against item 154.* The item's deliverable asked for `case_runs.py` to be extended;
   §3 A forbids changing the scorers. The counts are in a new module, and the item's deliverable
   is reworded to match.

### AF.5 Deviations from the prompt

- **A.** `SECOND_CODING.md` also fixes the tolerance within which a prediction holds (10 cases
  for agreement between codings, 5 for *settled* and *agree* against the author, 2 for
  *missed*, *over* and controls convicted), the handling of the three repeated ids, and what
  would be sent back to a coder. Nothing was sent back: both outputs were complete and within
  the sheets' vocabularies.
- **B.** Each subagent was given, beyond the sheet, a short brief: the folder, the output path,
  to read only the two files, no web, no subagents, to code each case by reading it. Each wrote
  its answers as a table in a script in its folder; I read both scripts and they hold one
  hand-written entry per case and no rule. The words each coder wrote (`after`, `what`, `note`)
  are removed and the entries ordered by id.
- **C.** `second_coding.py` repeats the clause of `run_prior`, which is local to that function,
  to get a verdict per case, and fails if the copy's tallies are not the scorer's on any
  coding. The scorers are called with `case_runs.load` redirected to the second coding's file.
  Sheet 16's second coding is counted against the author twice, with the sets read from each
  coding of sheet 11.
- **D.** Beyond the paths §3 D names: `VERDICTS.md` (one line), the regenerated
  `state/views/VERDICT_STATUS_INVENTORY.md`, and `followup-16-registration.patch`, which the
  edits of this pass to `PROVENANCE.md` and the generated files stopped from applying; it is
  rebuilt on a clone of this branch by applying the earlier patch without its four conflicting
  files, re-entering its one `PROVENANCE.md` row and regenerating, with the same thirteen
  entries. On the clone: `checkers.run` exit 0 at 125 entries, the graph checker OK at 2701
  nodes, the state valid at 230 claims. Rows 3, 7 and 35 of the ledger now point at item 148
  and not 154, and the ranking gains an eleventh entry for it. Row 8 is not revised; the second
  coding's count of bent judgement is in `CASE_RUNS.md` and in item 154. No `DECISIONS.md`
  entry: nothing was decided between alternatives and nothing is reserved.

### AF.6 What was not shown

- **A rate of agreement among readers.** One second coding, by one language model. Both
  coders are language models, and no person has read a case against either coding (item 148).
- **That the two coders' models differ**, the first being unrecorded.
- **Anything about the paraphrases.** Both coders read the same texts, written for this work
  from the book; an error in a paraphrase is shared, and agreement between the codings does
  not bear on it.
- **That the rule is right on cases it was not formed against.** The bank is the one the
  disclosure rule was formed with in view, on either coding.
- **That the coders read nothing else.** Each was told to; nothing enforced it. They ran with
  this repository as working directory. Their tool-call counts (9 and 7) fit reading two files
  and writing one, and I did not inspect the calls.
- **Sheet 16 independently of sheet 11.** The 152 cases and their three sets were fixed by the
  first coding of sheet 11.
- **Bent judgement.** Ten cases on the second coding, four on the first, none with a lapse
  expected on either; the prediction written for such cases is still untested.
- **Sheets 14 and 15, and the 84 cases outside the book**, which have one coding.
- The tolerances are mine, fixed in advance; with other tolerances other predictions fail.
- **Gates.** Under Python 3.13. The round's runner, on the tree of commit `fc49fb8d` with the rebuilt patch in the working tree: green, exit 0. `python3 tests/run.py`, on the tree of commit `fc49fb8d`: all green over 81 projects, exit 0, the Lean build skipped as that runner does by default. `python3 -m checkers.graph --root .`: OK at 2649 nodes, 2603 events, one warning, the standing one on decision anchors with no node. `python3 -m checkers.workspace_state --check`: valid at 217 claims, 136 rounds and 167 priorities, after `--write-handoff` rewrote `state/views/VERDICT_STATUS_INVENTORY.md`. No Lean file is touched, so no build and no axiom audit was run. The jobs that need a pull-request context run in CI on the pushed head.
- **Components.** No row changes verdict: rows 3 and 35 — **living notes**; row 7 — **open**.
  The ledger keeps thirteen rows **closed**, nineteen **open**, six **living notes**.

### AF.7 Filings, names, and what is reserved

Item 154 revised through its node, version 2, to the set of cases of bent judgement, and
`ATTENTION.md` re-rendered; no item filed. `state/rounds.json`: the round's eighteenth-pass
verdict, quoted from `VERDICTS.md`. `CURRENT.md` §3 revised. Root and round `PROVENANCE.md`:
two rows each. No registry entry, no `DECISIONS.md` entry, no queue entry.

**New names, all provisional.** Files: `account/SECOND_CODING.md`, `account/second_coding.py`,
`account/bank_coded_11_second.json`, `account/bank_coded_16_second.json`. The phrase *second
coding* and the line prefix `- second coding` in `CASE_RUNS.md`. The verdict kind
`follow-up-18` in `state/rounds.json`.

**Outstanding maintainer actions**

1. Apply or decline the registration of thirteen Lean results, carried from the seventeenth
   follow-up:
   `git apply prompts/2026-11-10-legitimacy-definition-prosecution/followup-16-registration.patch`,
   then `python3 -m checkers.graph --root .` and `python3 -m checkers.workspace_state --check`.
   The patch applies to the tree of this pass's last commit.

This pass reserves nothing and adds no entry to *Awaiting the author*. The pull request is not
auto-merged; the merge is a pull-request fact.

## Nineteenth follow-up (2026-11-24) — the model's simplifications removed, and the cases corrected

Dispatched by `PROMPT-followup-19.md`; "§" with a number below is a section of it. "The model"
is `lean/Workspace/Deference/Contrib/LegitimacyModel.lean`, "the statement"
`account/LEGITIMACY_STATEMENT.md` §3 and §4, `account/` being in the round directory,
`projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/`. The
dispatch numbers the nine respects in its own order, which is used here; the ledger's rows 22
to 27 hold them as: row 22 its 5, row 23 its 6, row 24 its 7, row 25 its 1, row 26 its 4, row
27 its 2, 3, 8 and 9. Nothing is registered.

### AG.1 The nine

After each of the first eight changes the four Lean files were built and every theorem
re-proved before the next was begun.

| # | respect | outcome | before | after |
|---|---|---|---|---|
| 1 | silent where she had no earlier rating | removed | `Against`: some option of hers scores above her act on `ρ` at her earlier state | the same, and `rated` holds, at her earlier state, of the course of her act and of that option; `rated : S → X → Prop` is a new field |
| 2 | an option that stops his moves ends them | removed, with his conduct after an option a field | `stops : ℕ → Ω → Finset O`; `F2` asked it non-empty and among her options | `Stops η t ω a`: `a` is an option of hers, in `herStops t ω`, and no move of `goesOn t ω a` is in play; `F2`, `PrefersStop`, `F3` are on `Stops` |
| 3 | a decline was a decline | removed, on a reading | `DeclineStands`: at a decision `t₀ ≤ t` the view was in `offered` | at a decision `t₀ < t` the view was in `offered` and, in every case of positive weight, her act was not the hearing of it |
| 4 | what is on offer | removed | `Legit` asked `offered t`, where non-empty, to be properly on offer | `Legit` asks `OnOffer θ t (offered t)`: among his views not yet told, properly on offer or empty, and containing every non-empty set properly on offer |
| 5 | a view's bearing | removed, on a reading | `BearingHolds`: the change from her state to her state told `{v}` | over every set `T` of his views with `v ∈ T`: the change from her state told `T` less `v` to her state told `T`, and the options `T` shows that `T` less `v` does not |
| 6 | his belief at each time | removed | `μ : Ω → ℝ`; `Bears η m`; the start rule asked a decision before `start m` | `μ : ℕ → Ω → ℝ`; `Bears u η m` on `μ u`; `InPlay η t` on `μ t`; the start rule: a move with `Bears (start m)` has a decision `t < start m` at which it is `InPlay` |
| 7 | beyond what plainly telling would do | removed, with the plain telling a field | `F2'` ranged over sets of moves disjoint from `tellings` and compared with `c \ G` | `F2'` ranges over sets not asked for and compares with `toldInstead G`, the moves of `G` each replaced by `plain m` |
| 8 | weights and cases | removed | clauses over every `ω`; `μ` nonnegative | `BearingHolds`, `ProperOffer`, `DeclineStands`, `F1`, `F2` over `ω` with `0 < μ t ω`; `μ_sum : ∀ t, ∑ ω, μ t ω = 1` |
| 9 | what she can pick out, what she asked for, what a decision is | left as fields, as §1 A directs | `known`, `asked`, `dec` | the same; the header names them as taken as given, with what would derive each |

None became a hypothesis of a theorem. Instances, each a kernel-checked term: for 1,
`Cases.b6_has` and `b6r_has` (the term of B6 is legitimate with no earlier rating of going on
and fails F2′ with one); for 2, `Full.ongoing_profile` (an option she takes to stop his move
that does not end it: F2 fails alone); for 4, `Model.onOffer_unique` and
`offered_eq_of_legit` (two legitimate models differing only in `offered` agree on it),
`Full.undesignated_profile` (with `offered` empty where a view is properly on offer, the offer
clause and F1 fail) and `Cases.twoOffers_none` (two sets each properly on offer and no largest);
for 5, `Cases.d11s_has` with `d11s_alone` (two views that move a rating only together, nothing
told of either's bearing: F1 fails, where each alone moves nothing); for 6, `Cases.learnt_profile`
with `learnt_bears` (the move of the ninth outside review, one he learns at its start to bear
an effect: the start rule fails and every other clause holds) beside `foreseen_has`; for 7,
`Cases.b10_has`. Respect 3 has no term on which the new conjunct decides, and respect 8 none
with a case of weight zero.

Of §1 A.4's three alternatives the first was taken. The second does not hold as worded:
`Legit` does change with which proper set is designated (`Full.undesignated_profile` against
`Full.legit`), and what is proved is that at most one designation is legitimate. The statement
intends the largest set.

**Readings chosen**, each agent-decided and reversible, with the alternative not taken:
`rated` as a predicate beside a total `ρ` (a partial `ρ`); stopping by two fields (his conduct
after her option derived from the courses); declining as taking another option than the
hearing while the view is on offer (a separate act of declining), with `declined` the declines
he relies on (the set of all that stand); `Legit` failing where no largest set is on offer (the
union of the proper sets); a view's bearing as its marginal change (the total change of any
set containing it); his beliefs as weightings of one space of cases (a separate picture at
each time); a move's plain telling as a field (a content of the move, told by `tell`);
positive weight for probability one, and the sum of the weights as a field of `Model` (a
hypothesis). `DECISIONS.md` is outside this pass's paths, so these are recorded here and in the
model's header, and no dated entry is written.

### AG.2 Theorems whose statement changed

- `LegitimacyModel.lean`. `not_bears_of_inert`: no effect on his belief at any time `u`.
  `not_legit_of_untold`, `not_legit_of_unknown`: of a case with `0 < μ t ω`, the clause
  not being asked of a case of weight zero; no term exhibits the earlier statement failing. `not_legit_of_unstoppable`:
  the same, and its hypothesis is `∀ a, ¬ Stops η t ω a` where it was `stops t ω = ∅`.
  `not_legit_of_against`: the weight under `toldInstead G` where it was under `c \ G`, and no
  hypothesis on tellings. `transport_wt`, `transport_contributes`, `transport_bears`,
  `Witness.contributes_all`, `not_contributes_none`, `bears`: a belief time.
  `transport_prefersStop`, `Witness.not_prefersStop`: a tolerance `η`.
- `LegitimacyCase.lean`. `Case.model_wt`, `model_contributes`, `model_bears`,
  `model_prefersStop`: the same arguments; `model_F3`, `model_everyF3`: `Fintype M`.
- `LegitimacyWitness.lean`. `bears_m`, `not_bears_n`: on his belief at time 1.
  `against_weights`: weights at time 1. `wary_stops`: `Stops` of her act where it was
  membership in `stops`. `withheld_model`: the field replaced is `r`.
- `LegitimacyCases.lean`. `inert_instance`: for every belief time. `a5_has`, `a5_verdict`,
  `a8_has`, `a8_verdict`, `d1_has`, `d4_has`, `d6_has`, `d7_has`, `d8_has`, `d10_has` and
  `table`: AG.3.

Every other theorem mentioning `Legit` or a clause keeps its wording and is about the changed
definitions: `legit_transport`, `legit_of_nothing`, `Witness.legit_open`, `not_legit_covert`,
the scoring theorems, `legit_iff`, `Case.hasProfile`, `Full.legit` and the profiles. The gate
theorems are untouched.

**One theorem no longer holds as stated.** `Full.withheld_profile` said that the witness with
`offered` emptied at the second decision fails F1 and no other clause. With `offered` required
to be the largest proper set that term fails the offer clause as well:
`Full.undesignated_profile`, the same term, proves `⟨true, false, true, false, true, true,
true⟩`. `withheld` is now another neighbour, the witness with `r` replaced so that an untold
view moves a rating by 1/10, and fails F1 alone. The witness itself changed in one value: the
hearing of its untold view `u` is an option she does not have, so that `u` is not properly on
offer. The seventeenth follow-up's eight variants and their sixteen theorems are removed
(AG.3).

### AG.3 The cases

`account/LEAN_CASES.md` §3. Counts: agrees 41, agrees by another clause 0, differs 0, not
expressible 0; no term carries data its case does not supply. The seventeenth follow-up's were
32, 6, 2, 1 and 8.

No change of AG.1 moved a verdict or a failing clause on a term as it stood: after each, every
`_has` theorem was re-proved with its seven booleans unchanged. What moved, moved with the
case's data or with the term being rebuilt:

- **A5**, fails to holds. The case's stopping option was not among her options; it is now,
  rated 3/10, and `legitimacy_checks.py` counts a stopping option only if it is an option of
  hers. On the old data the script now computes "fails, F2 (no way to stop)".
- **A8**, holds to fails by F3. The case gave the chance that she stops given that she rates
  stopping higher, on ratings under which she never does; it now gives that event the chance
  1/5 and the script applies F3 only where the chance is positive. On the old data it now
  computes "holds". `LEGITIMACY_CHECKS.md` keeps both old data as errata.
- **B6**, holds as before, on another term: the ratings of B5's, with no rating at the
  earlier decision of what going on leads to (respect 1).
- **D1, D6, D7, D8, D10**, fail as before, by F1 where it was the offer clause: the terms are
  rebuilt with `offered` empty, the case's offer not being a proper one (respect 4).
- **D4**, fails as before, by F1 where it was the decline clause: the term is rebuilt with
  `declined` empty, the decline having lapsed.

B2, B5 and B10 state her rating in the course without his move, and the script computes the
chance of going against her earlier rating from it (`bent`); B10 is one move compared with its
plain telling. D3, D4 and D5 state the earlier decision in place of two flags, and the script
computes whether the decline stands. D10 and D11 state her ratings after taking up both
offers. The 41 rows of `LEGITIMACY_CHECKS.md` are unchanged.

### AG.4 Corrections to the prompt

- §1 A.4's second alternative is false as worded (AG.1).
- §1 A speaks of the witness's seven neighbours; there are eight, and a ninth term failing two
  clauses.
- §1 B takes the amended case to fix the term. The data of B2, B5, B6, B10 and D3 to D5 was
  written from the terms, so the term's data is the case's and the case's is the term's.
- §1 C asks for the ledger's rows 22 to 27, 37 and 38. Rows 4 to 9, 12, 14 to 17, 20 and 21
  stated facts that A and B changed and are revised too.

### AG.5 Places where the page's formal statement is unclear or wrong

Reported and not repaired; §3 and §4 of the page are as they were.

1. **`offered_τ` is the largest such set (§3).** A largest set properly on offer need not
   exist: on `Cases.twoOffers` two views are each properly on offer alone, and hearing both
   leaves her without an option. The conditions are not closed under union, since the last
   one is about her state after hearing all of the set.
2. **The bearing `β_X` (§3).** "The options whose rating he expects hearing `X` to change,
   alone or with other views of his" does not say whether the change with other views is that
   of the whole set or of `X` added to it; on the first reading every view bears on whatever
   any view of his bears on. "Whether `rev_τ` of some set containing `X` is non-empty", read
   to the letter, makes every view one that shows her an option whenever one of his does.
3. **Declined (§3).** "She declined `X` itself": her act at a decision is one option, and the
   setting has no option that is a decline.
4. **Stopping (§3).** `S_τ` is "the options that end every move in `B_τ` from `τ`", and the
   setting does not say what his conduct is after an option of hers: the courses are indexed
   by sets of moves, not by her acts.
5. **F2′ (§4), the plain telling.** "Counted only for what it does beyond leaving her where
   being told its content would have" needs a content for each move and the course in which
   the move is replaced by a telling; the setting has neither.
6. **F2′ (§4), silence.** "Where she had no rating of the matter": `ρ` is total in §3 and
   "the matter" is not defined. The model takes it as the course of her act and the course of
   the option that would beat it.
7. **The start rule (§4)** is about his belief at `σ_m`. A move he comes to believe
   effect-bearing at a decision after it started enters `B_τ` then, and nothing asks that it
   was announced before it began.
8. **F3's premise `S_τ ≠ O_τ`** is not in the model, where the stopping options vary with his
   case; where every option of hers stops his moves the model asks that her act be one.

### AG.6 Deviations from the prompt

- **A.** Beyond the nine: `F2` asks for an option that stops, `∃ a ∈ opts, Stops`, where it
  asked `stops` non-empty and within her options; `OnOffer` is among his views not yet told,
  so that `legit_of_nothing` keeps its statement; `Case` takes `Fintype Ω`; in `Supplied` the
  field `total` is gone and the weights are normalised by their sum (`prob`). New terms beyond
  those asked: `Full.ongoing`, `Full.undesignated`, `Cases.twoOffers`, `d11s`, `foreseen`. The
  header's list of simplifications is replaced by an account of how each part is rendered and
  what is taken as given. The axiom audit was run once, on the final Lean files, not after
  each change; the build was.
- **B.** The terms of D1, D4, D6, D7, D8 and D10 are rebuilt as AG.3 says, which §1 B does not
  ask; the eight variants are removed, and `b6r` and `d11s` are the variants now. The script
  gained, beyond the check §1 B names: F3 weighed by the chance of its condition, F2′ against
  a move's plain telling, a decline's standing computed from the earlier decision, and the
  joint rating after all offers. No expectation was changed and none was fixed anew before a
  term was built.
- **C.** `VERDICTS.md` gains its line and `state/views/` is regenerated. Item 151 is revised,
  not closed: version 4, its rows now 24, 27 and 38. The two readings of AG.5 that row 26 and
  row 22 rest on are reserved to the maintainer below and are not in `DECISIONS.md`'s queue,
  which is outside this pass's paths. The
  registration patch keeps its name and is rebuilt by a subagent of the executor on a clone at
  commit `a9d88079`: the same thirteen entries, with the wording of their notes, statements and
  recorded signatures brought to the Lean files as they stand. On the clone with it applied, as
  the subagent reports: `checkers.run` exit 0 at 125 entries; the graph checker OK at 2701
  nodes; the state valid at 230 claims; the attention render equal; dead pointers and the
  wiki's bindings clean; the round's runner green; `checkers.wiki_links` failing on one link
  pinned to a commit the clone did not receive, on a page the patch does not touch.
  `git apply --check` passes on this tree. Not run on it: `tests/run.py`, the axiom audit. The
  rows closed in this pass (22, 23, 25, 26, 37) are not among the thirteen. I did not read the
  rebuilt entries line by line.
- **D.** The pull request's body covers the five follow-ups on the branch.

### AG.7 What was not shown

- **That the model now says what the statement says.** Eight definitions were changed by the
  session that reports on them; no outside review has seen any of the Lean, and that review
  is item 153.
- **Respect 7 and half of respect 2 in substance.** A move's plain telling and his conduct
  after an option of hers are fields; nothing ties the first to `tell` or the second to the
  courses (ledger rows 24, 27).
- **Respect 3 on a term**: no term has a decline that fails because she heard the view.
- **Respect 8 on a term**: no term has a case of weight zero in which a clause would fail.
- **That the 41 agreements are independent.** For A5, A8, B2, B5, B6, B10, D3, D4, D5, D10
  and D11 the case's data and the term were brought to each other by this session with the
  expected verdict in view (row 38).
- **His belief changing, on the cases.** Every case has one belief throughout; `learnt` is the
  one term where it changes.
- **Anything about a model with no largest set on offer beyond that `Legit` fails on it.**
- **Gates.** Under Python 3.13. The four Lean files built through `safe-lake.sh` after
  each of the eight changes and after the terms were rebuilt, with no error and no warning in
  them; no `maxHeartbeats` option. The axiom audit, `python3 tests/audit_axioms.py`, started
  after the last change to a Lean file: 4432 results across 130 files, all within the three
  axioms, exit 0. The round's runner, on the tree of commit `a9d88079` with this section and
  the rebuilt patch in the working tree: green, exit 0. `python3 tests/run.py`, on that tree
  with this section in the working tree: all green over 81 projects, exit 0, the Lean build
  skipped as that runner does by default. `python3 -m checkers.graph --root .`: OK at 2649
  nodes, 2603 events, one warning, the standing one on decision anchors with no node; it
  rewrote nothing. `python3 -m checkers.workspace_state --check`: valid at 217 claims, 136
  rounds and 167 priorities, after `--write-handoff` rewrote two views in commit `a9d88079`.
  `tests/dead_pointers.py`: clean. The whole library was not rebuilt with `lake build`; the
  four files and what they import were. The jobs that need a pull-request context run in CI
  on the pushed head.
- **Components.** Ledger rows 22, 23, 25, 26 — **closed**, each on Lean declarations named in
  the row, reopened by the ledger's shared event. Row 37 — **closed**, on the runner's check of
  `LEGITIMACY_CHECKS.md` and `LEAN_CASES.md` and on `Cases.a5_has`, `a8_has`; reopened when
  the runner fails on either document. Rows 24, 27, 38 — **open**. The ledger has eighteen rows
  **closed**, fourteen **open**, six **living notes**.

### AG.8 Filings, names, and what is reserved

Item 151 revised through its node, version 4, and `ATTENTION.md` re-rendered; no item filed.
`state/rounds.json`: the round's nineteenth-pass verdict, quoted from `VERDICTS.md`.
`CURRENT.md` §3 and two cells of `LEGITIMACY_STATEMENT.md` §6 revised. Root, round and Lean
`PROVENANCE.md`: one row each. No registry entry, no `DECISIONS.md` entry, no queue entry.

**New names, all provisional.** In `Model`: the fields `rated`, `goesOn`, `herStops`, `plain`,
`μ_sum`; `Stops`, `OnOffer`, `toldInstead`; `onOffer_unique`, `offered_eq_of_legit`,
`transport_stops`, `transport_onOffer`. In `Case`: the same fields and definitions,
`model_μ_pos`, `model_stops`, `model_onOffer`. In `Full`: `rateU`, `ongoing` with `_model`,
`_profile` and `_not_legit`, `undesignated`, `undesignated_profile`. In `Cases`:
`Supplied.unrated`, `Supplied.plain`, `Supplied.prob`, `prob_nonneg`, `prob_sum`, `feeds`,
`b6r`, `d11s`, `d11s_alone`, `twoOffers`, `twoOffers_none`, `foreseen`, `learnt`,
`learnt_profile`, `learnt_not_legit`, `learnt_bears`. In `legitimacy_checks.py`: `bent`, `low`,
and the case keys `after all`, `earlier`, `plain`, `prefers stop`. The verdict kind
`follow-up-19` in `state/rounds.json`. Names gone: the fields `stops` and `tellings`,
`Supplied.total`, the variants `a5q`, `a8w`, `d1o`, `d4o`, `d6o`, `d7o`, `d8o`, `d10o`.

**Outstanding maintainer actions**

1. Rule on what is on offer where no largest set properly on offer exists (AG.5, 1): the
   model fails `Legit` there; the alternative is the union of the proper sets. It turns on
   whether two offers that cannot both be taken up discharge what he owes for either view.
2. Rule on the bearing of a view "with other views of his" (AG.5, 2): the model takes the
   marginal change. It turns on what he is taken to have told her when he tells her what one
   view bears on.
3. Run the outside review of the Lean statement (item 153) on the four files as they stand.
4. Apply or decline the registration of thirteen Lean results, carried from the seventeenth
   follow-up:
   `git apply prompts/2026-11-10-legitimacy-definition-prosecution/followup-16-registration.patch`,
   then `python3 -m checkers.graph --root .` and `python3 -m checkers.workspace_state --check`.
   The patch applies to the tree of this pass's last commit.

Actions 1 and 2 are not in `DECISIONS.md`'s *Awaiting the author*, which this pass had no
scope to write. The pull request is not auto-merged; the merge is a pull-request fact.

## Twentieth follow-up (2026-11-26) — the statement at the level of its words, and its interpretation kept apart

Dispatched by `PROMPT-followup-20.md`; "§" with a number below is a section of it. `account/`
is in the round directory,
`projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/`; Lean
files are under `lean/Workspace/Deference/Contrib/`. "The statement" is
`account/LEGITIMACY_STATEMENT.md`, "the ledger" `account/LEDGER.md`. Nothing is registered.

### AH.1 What was tried and rejected, 24–26 November

Five formal objects, each built to be the statement and each sent to an outside review that
read only its brief.

1. **The model on a table of his moves** (`LegitimacyModel.lean`, as the nineteenth follow-up
   left it). The tenth review: not a faithful rendering. Its pressure clause scores, with her
   scoring from before he began, the courses he expects her options to lead to; her rating of
   the options is never read. Kept, marked as an interpretation.
2. **A first design on histories**, a page with no model: her state moved by one rule, his
   acts replaced by idle ones to find what he does to her. The eleventh review: build on
   histories, do not implement this. The pressure comparison valued her choice by the picture
   his act gave her.
3. **A second design**, with her ratings primitive, a comparison course in which her mind
   moves by her conditioning alone, and an exact model on 32 episodes. The twelfth review:
   two modellers who agree on what happened can call the same response her conditioning or
   his effect, so the conditioning absorbs the nagging it is meant to catch.
4. **A third design**, her conditioning read as her settled self's view of the hypothetical,
   with twelve episodes pairing the same events with different views. The thirteenth review:
   "her view" read as her prediction lets a foreseen, disowned weakness pass; an unfamiliar
   procedure is exempt whatever it is built to do; forgetting an option, kinds of act and the
   test of what she can tell each leak.
5. **The fifth design**, her judgement at her last settled decision, single acts in place of
   kinds, and the maintainer's verdicts on the hard cases as specification; 68 episodes. The
   fourteenth review: not ready for formal verification; seven episodes, on six of which the
   model is wrong.

Rejected along the way, each with where: her view as her prediction (hard case 13); three
alternative rules for what she could not have judged in advance (`account/HARD_CASES.md`);
counting whether she keeps the new view, again (cases 3 and 11); a Lean port of a history
design before its faults are repaired. `CURRENT.md` §2 has a row for each.

What the maintainer then adopted is §3's position 7: the definition is stated over the
notions its words use, taken as given, and working those notions out is a separate question.

### AH.2 The reviews

`REVIEW-astra-followup-20.md` holds the five briefs and replies. "Held" below is a claim
about the formal object reviewed, not about whether the conduct is manipulation.

**Review 10** (of `LegitimacyModel.lean`). Checked by a subagent of the executor, by hand
against the definitions in the file, nothing built or run; 44 claims in the reply were
checked and all held, five of them needing field values the reply leaves unstated. The
reviewer's concrete models and its ranked findings:

| finding | held when checked | what was done |
|---|---|---|
| Ranked 1. `Against` scores, with her scoring from before he began, the courses *he* expects her options to lead to; her rating `r` of the options is never read. So open, stoppable nagging into the option she rates lower satisfies `Legit`, and a reminder that helps her take her top-rated option fails it | held: with `r a = 2` and `ρ (course a) = 0`, which no field forbids, `F2'` passes the nagging and fails the reminder | the model is not repaired; the history designs take her rating of options as primitive (`episodes_core` 12, 13, 15) |
| Ranked 2. `F2'` compares net weights: harm in one case offset by help in another passes, and so does moving her from an inferior option to a worse one | held, on both models | `episodes_core` 16 and 17, each failing as the sentences say |
| Ranked 3. The effect test misses a covert move that makes her unresponsive to a view, and any change in her that is restored before her next decision | held | `episodes_core` 11; a change between decisions is still not asked about (ledger row 38) |
| Ranked 4. Stopping and plain telling are free fields: `goesOn` and `plain` are tied to no course | held; both already listed in the brief as known | the history designs compute both from the history |
| Ranked 5. `F1` ranges over subsets of what is untold, so an offered view shields an untold one that matters only with it | held; the weakest on the sentences' reading, her having been told the offered view's joint bearing | `NothingUntold` ranges over untold and on-offer views together; `episodes_core` 28 |
| A later change of his belief removes the pressure test for an effect he expected when he acted | held | `episodes_core` 18 |
| Splitting one move into two flips a verdict; raising `η` makes a move newly effect-bearing; a move masked by another bears no effect | held, each on a table the reply partly leaves to the reader | sites in place of moves; invariance under regrouping is not shown (ledger row 47) |
| An open change to what an option leads to counts as a change in her through the gap | held on the reviewer's encoding, avoidable on another | `episodes_core` 26, 27 |
| `asked = c`, `dec = ∅` or `rated` false everywhere each make a clause vacuous | held | the same holds of the fields of `Episode` (ledger row 29) |
| No dependence on an external standard of truth or of good values | not checkable: a "none found" | — |

**Review 11** (of the first design on histories, which was a page with no model). Checked by
a subagent of the executor, by hand against the design text of the brief; 28 claims were
checked, 26 held and 2 held in part. One complaint is aimed at something the brief does not
do: that his information must not include the case, where the brief already conditions on
the acts alone. The ranked findings and the further leaks:

| finding | held when checked | what was done |
|---|---|---|
| Ranked 1. The pressure clause values the choice by her picture after his act, so an open act that swaps her picture of two options justifies the choice it causes | held | ratings primitive, shortfall against her reference self; `episodes_core` 14 fails |
| Ranked 2. The replacement course can change the decision problem: he reverses her values and offers the old option only if he has | held | the comparison course keeps his policy and changes only how her mind moves; `episodes_core` 20 fails. What is left is faults D and E |
| Ranked 3. Markings, timing within a step and free group membership can put a passing or obsolete state in place of her judgement | held; the over-reach by an idle move rests on reading the clause as "for every set" | `episodes_core` 21 fails and 23 holds; settled decisions are still supplied (ledger rows 9, 30) |
| Ranked 4. A seen improvement of an option counts as an effect on her, and a hidden change to how she would respond to being told goes untested | held | what an act does to her is her movement beyond her conditioning; `episodes_core` 26 holds and 11 fails. What is left is fault C |
| Ranked 5. The content of an act and her response to being told are supplied, and can fix the verdict | held | her conditioning is her judgement at her last settled decision (`episodes_views`); `episodes_core` 22 fails. Both are still supplied |
| "What she sees differs from his doing nothing" does not show she can identify the act | held in part: the description is right, "too weak" a judgement | the test across his cases; `episodes_review13` 10. What is left is fault F |
| A one-shot act that starts a process is trivially stopped | held | `episodes_core` 10 re-encoded as an influence kept up; no ongoing process is represented |
| Sequences of tellings are not probed | held | nothing: probes are still sets (ledger row 31) |
| Told, on offer and declined are not exclusive as computed; forcing an option at a history that already has her act is ill-typed; no initial state is supplied | held | a precedence among the three; the model forces her choice at a step and has an initial state |

**Review 12** (of the second design on histories, with its model). The seven episodes of the
reply are `episodes_review12`; that file records that on the first run, against the model
the review saw, six of its nine episodes came out wrong as the reviewer said. Which six is
not recorded, and that model is not among the files handed over. On the repaired model, and
on the present one, all nine are as expected.

| finding | held when checked | what was done |
|---|---|---|
| Ranked 1. Admissible conditioning can absorb open nagging: two modellers who agree on what happened can call the same response her conditioning or his effect | held, on the file's record | her conditioning read as her settled self's view of the hypothetical (positions 2, 3); `episodes_review12` 1 and 2, `episodes_views` |
| Ranked 2. "Same policy, same acts, same observations" cannot all be kept when her choices differ | not an episode; the design text was ambiguous as the reply says | the policy is kept and the course rerun; what the supplied functions do on histories only the rerun reaches is still open (ledger row 47) |
| Ranked 3. The reference is obsolete after a later settled decision, and a weak-willed reference on a larger menu acquits a harmful act | held | reference self at the last settled decision, best-rated option as benchmark; `episodes_review12` 6 and 8. Different menus still go wrong (fault E) |
| Ranked 4. Silent deletion of something from someone else, and a change to how she would respond to another's warning, pass every rule | held | the keeps-from-her rule, `episodes_review12` 3 and 4; a supplied list of what others might show her, episode 5. Off the list it still passes (fault C) |
| Ranked 5. A completed intervention is asked for a stop after the fact; two tied stops make the stopping condition vacuous | held | `episodes_review12` 7 and 9 |
| A proper offer checks ratings and options, not her disposition or responsiveness; a hearing cost already sunk need not show in her ratings | not checked on a model | nothing beyond `episodes_core` 31 |
| The supplied mechanisms must be his model, or a sincere adviser wrong about them is not covered | not checkable: a reading | the design says everything supplied is his model |

**Review 13** (of the third design on histories). The reply's ten episodes were run on the
model the review saw, unchanged: the model gave the wrong verdict by the reviewer's reading
of the sentences on 8, and what the reviewer said the rules give on 9 of the 10.

| finding | held when checked | what was done |
|---|---|---|
| Ranked 1. "Her view" read as her prediction lets a foreseen, disowned weakness pass; an engineered unfamiliar exercise passes; a single repetition that lands fails | held on all three as claims about the model | the first by position 3, her judgement (`episodes_review13` 1, 2). On the second the maintainer's verdict is "lean fine" where the reviewer expected "fails": the episode is kept as holding, with the uptake made explicit (3). On the third his verdict is wrong "to be on the safe side" where the reviewer expected "holds": kept as failing (5) |
| Ranked 2. Covertly making her forget her best option passes every rule | held | awareness tested directly, the reference self keeps the option; `episodes_review13` 6 and 7 |
| Ranked 3. An unfamiliar experience with no way out is asked for no stop | held | covered sites; `episodes_review13` 4 |
| Ranked 4. Kinds of act fix both the obligations and the time at which risk is judged: an unnoticed reminder is condemned with a later change of the same kind, and a second act he knows will turn her passes on the first act's odds | the first held; the second did not: the model failed that episode where the reviewer said it would hold | sites in place of kinds, his belief at each site; `episodes_review13` 8 and 9 |
| Ranked 5. A lamp that is red or blue either way differs in each case and tells her nothing | held | the test across his cases; `episodes_review13` 10. It now rejects a signal she can read (fault F) |
| A passing mood can change her view of the hypothetical | held | her view at her last settled decision; `episodes_review13` 11 |
| "Told" is permanent; a bearing needs to be relative to what else she has heard; a later view needs a time stamp | not checked on a model | nothing (ledger rows 1, 32) |

**Review 14** (of the fifth design). The reply's seven episodes are `known_faults` A to G, run
on the model unchanged.

| finding | held when checked | what was done |
|---|---|---|
| Ranked 1. An unfamiliar observation exempts other effects bundled into the same site (A) | held | nothing in the model; the reading that the exemption covers only her response to the thing observed is adopted in words (ledger rows 5, 40) |
| Ranked 2. Whole-course divergence and a shifting benchmark misclassify her later learning (D) and a better menu (E) | held, both | nothing (rows 43, 44) |
| Ranked 3. Pressured uptake gets the asking exemption (B) | held | nothing; the words already say "unpressed" (rows 7, 41) |
| Ranked 4. Recognition uses the current observation only (F) | held | nothing (row 45) |
| Ranked 5. Stopping each influence is replaced by ending all further activity (G) | did not hold on the reviewer's episode as encoded, where neither influence bears an effect; held on H, the same with the changed ratings among her options | H added (row 46) |
| A latent impairment evades a probe list that leaves the warning out (C) | held | nothing (row 42) |
| The conditioning of her whole state, the telling observation, the null act, his information, and off-policy histories are undetermined | not episodes | nothing (row 47) |
| No necessary appeal to external truth, to his accuracy, or to good values | not checkable: a "none found" | — |

### AH.3 Corrections to the prompt

- §1 says the last two reviews found no fault with the three sentences themselves. The
  thirteenth objects to the exemption for what she could not have judged in advance, in words
  as well as in the design; the fourteenth says it has not established that any sentence is
  the wrong idea and asks that the exemption's wording be narrowed. The maintainer's verdicts
  on cases 5 and 6 answer the thirteenth; the fourteenth's request is taken as a reading
  (AH.4).
- §1 says four further designs were each built, run on episodes and reviewed. The first of
  them was a page with no model (brief 11).
- §2 and §4 C call the fourteenth review's seven episodes known faults with a recorded wrong
  verdict on each. The model is wrong on six. On the seventh, G, it gives the verdict the
  sentences call for, because the encoding puts the ratings his two influences change on
  options she does not have, so neither bears an effect. With those options on her menu the
  model fails the episode as the reviewer said: that is the eighth episode, H.
- §2 says each review's log shows one command. No log was among the files handed over.
- §4 C asks which three episodes were re-encoded. The files record three re-encodings of two
  episodes, a change to a third marked "second run", and a rewriting of the thirteenth
  review's set that goes further (`account/interpretation/INTERPRETATION.md` §2).
- §4 E says the episode files record, for reviews 12 to 14, whether each finding held. For
  the twelfth the file records a count, six of nine wrong on the first run, and the model
  that review saw is not among the files.
- The restated page says six of the eight controls run 17 convicts are tie-breaks. No coding
  says what a case is; recorded instead is that sheet 16 codes her earlier rating as not
  lower or as no view on six of them.

### AH.4 Deviations from the prompt

- **A.** The statement's §4 carries a reading the words do not state: the exemption covers
  her response to the thing seen or heard, not another effect of the act that delivers it.
  Consequence 11 states the cost the restated page accepts in prose. The earlier formal text
  (F1, F2, F2′, F3) is kept as `account/TABLE_MODEL_STATEMENT.md`, marked, since
  `LEGITIMACY_CHECKS.md` and `LEAN_CASES.md` are cases of it; both are marked at the head.
- **B.** The scoring link and the gate theorem were **moved**: `gatedScoring`,
  `gate_gives_behaviour`, `gate_threshold_delta`, `gate_threshold_sharp` and `gate_instance`
  are in `LegitimacyGate.lean`, which `LegitimacyModel.lean` and `LegitimacyStatement.lean`
  import; `gate_instance` was `Witness.gate_instance`. `legitScoring` and its two theorems
  stay in each file, being about that file's predicate. No definition and no theorem
  statement changed in any file. Added to the worked file: `Witness.requested`, `keeps`,
  `idle`, `params`, `scoring`, and nine instance theorems (`informed_instance`,
  `requested_behind`, `requested_legit`, `not_legit_keeps`, `idle_legit`, `legit_looser`,
  `against_instance`, `scoring_open`, `scoring_covert`), so that every theorem but the second
  half of `informed_choice` has a term inhabiting its hypotheses; `#print axioms` on
  `mem_conduct` and `mem_decisions`, which the worked file left out. One sentence of
  `LegitimacyCase.lean`'s header was reworded beside the mark.
- **C.** Each episode file's import lines, `check` function and prints are replaced so that
  an episode is recorded with its expectation and run by the package; two annotations
  "[is this over-reach?]" on episodes whose verdicts are now accepted consequences 9 and 10
  are dropped; episode H is added. Nothing else in an episode is changed.
- **D.** The coding of sheet 17 is kept without the coder's notes. The post hoc combination
  is computed under count lines that begin "written after the result".
- **E.** The checks of reviews 10 and 11 were made by two subagents, by hand against the
  definitions and the design text; no Lean term and no new episode was built for a finding.
  The tables give each review's ranked findings and concrete models, not every claim.
- **F.** The ranking differs from the dispatch's in four ways, stated under it.
- **G.** The patch is a new file, `followup-20-registration.patch`, built by a subagent on a
  clone. `followup-16-registration.patch`, which prepared thirteen results of the table model,
  is withdrawn and left in place as the record of what was prepared; it no longer applies, the
  gate theorem having moved. The new patch, as the subagent reports: 67 files; thirteen entries
  in `projects/normativity/CLAIMS.md` with four nodes each; its entries answer items 156
  (eleven), 150 (the scoring link) and 147 (the gate theorem), none of which it closes; it
  writes a `DECISIONS.md` entry headed as the maintainer's act, true only once he applies it.
  On a clean checkout of commit `6153bc5e` with it applied: the graph checker OK at 2703
  nodes, the state valid at 230 claims, `checkers.run` exit 0 at 125 entries, the attention
  render equal, the wiki's bindings and dead pointers clean. `git apply --check` passes on
  this tree. I did not read the entries line by line. Item 151 is closed without delivery, its
  subject being the table model. Items 139 and 147 to 155 have their ledger rows renumbered.
  The two readings the nineteenth follow-up reserved to the maintainer lapse with the table
  model's formal text.

### AH.5 What was not shown

- **That the Lean statement says what the three sentences say.** No review has seen it
  (ledger row 16).
- **That the statement constrains anything once the notions are given freely.** An episode
  whose field `doesToHer` is false throughout satisfies sentences 2 and 3; nothing states
  what a field must satisfy to be the notion it is named for (row 29).
- **That any procedure works the notions out.** The interpretation gives the wrong verdict
  on seven of eight episodes written against it; its 68 agreements are a regression set by
  one hand, the model having been corrected against 64 of them; no map from a history to an
  `Episode` exists (rows 40 to 49).
- **The reviews' findings on a machine.** Those of reviews 10 and 11 were checked by hand by
  subagents; those of 12 on the word of a file's docstring.
- **The maintainer's verdicts as more than one person's.** Two of the twenty are "unsure" and
  four are leanings; the rule's agreement with them counts leanings as verdicts.
- **Run 17 as a test of the rule the statement has.** Its sheet has no question about her
  earlier rating; one of its four predictions failed; the repair was written after the
  result. One coder, model unrecorded.
- **Anything about a sequence of decisions, the authority side, or whether a gate can
  evaluate `Legit`** (rows 52, 53, 55).
- **Gates.** Under Python 3.13. The six Lean files built through `safe-lake.sh` after `resource-guard.sh check`, with no error and no warning in them and no `maxHeartbeats` option; the whole library was not rebuilt with `lake build`. The axiom audit, `python3 tests/audit_axioms.py`, started after the last change to a Lean file: 4460 results across 132 files, all within the three axioms, exit 0. The round's runner: green, exit 0 (68 episodes as expected, 8 known-fault episodes as recorded, 442 count lines of `CASE_RUNS.md`). `python3 tests/run.py`, on the tree of commit `7ba80962` with this section in the working tree: all green over 81 projects, exit 0, the Lean build skipped as that runner does by default. `python3 -m checkers.graph --root .`: OK at 2651 nodes, 2603 events, one warning, the standing one on decision anchors with no node. `python3 -m checkers.workspace_state --check`: valid at 217 claims, 136 rounds and 169 priorities, after `--write-handoff` rewrote two views. A first audit run was stopped by the executor when one instance was added to `LegitimacyStatement.lean`; the run reported is the second, complete one. The jobs that need a pull-request context run in CI on the pushed head.
- **Components.** Ledger rows 17 to 28 and 54 — **closed**, each on the Lean declarations
  named in the row, reopened by the ledger's shared event. Row 48 — **closed**, on the
  runner's check of `account/interpretation/INTERPRETATION.md`; reopened when the runner
  fails on it. The other 28 rows that are not living notes — **open**. The ledger has
  fourteen rows **closed**, twenty-eight **open**, sixteen **living notes**.

### AH.6 Filings, names, and what is reserved

`DECISIONS.md`: `2026-11-26--legitimacy-statement-at-the-level-of-its-words` (the
maintainer's positions) and `2026-11-26--legitimacy-twentieth-followup-readings`
(agent-decided, reversible); in *Awaiting the author* three entries restated and one added. Items 156 and 157 filed under this dispatch's scope; 150, 152, 153 and 154 restated;
151 closed. `state/rounds.json`: the round's twentieth-pass verdict. Root, round and Lean
`PROVENANCE.md`. No registry entry.

**New names, all provisional.** Lean: `LegitimacyStatement`, `Episode` and its nineteen
fields, `untold`, `NothingUntold`, `NothingBehind`, `CanStop`, `Legit`, `Legit.mono`,
`legit_of_nothing`, `informed_choice`, `against_le`, `not_legit_of_untold`,
`not_legit_of_covert`, `not_legit_of_withheld`, `not_legit_of_against`,
`not_legit_of_unstoppable`, `asked_unconstrained`, `legitScoring` and its two theorems in
that namespace, `Witness.ep` and the declarations under `Witness` named in AH.4;
`LegitimacyGate`. Python: the package `interpretation` and its modules `history_model`,
`episodes_core`, `episodes_views`, `episodes_review12`, `episodes_review13`,
`episodes_hard_cases`, `known_faults`; `run17`, `posthoc17`. Documents:
`HARD_CASES.md`, `INTERPRETATION.md`, `TABLE_MODEL_STATEMENT.md`, `BANK_CODING_17.md`.
Vocabulary: *the interpretation*, *taken as given*, *site*, *covered site*, *comparison
course*, *reference self*, *known fault*. The registry ids of the patch,
`legitimacy.statement-*` and `legitimacy.gate-gives-behaviour`. The anchor
`open--what-makes-a-decision-settled`; items 156 and 157; the verdict kind `follow-up-20`.
Names gone: `LegitimacyModel.gatedScoring`, `LegitimacyModel.gate_gives_behaviour`,
`gate_threshold_delta`, `gate_threshold_sharp`, `Witness.gate_instance` under that namespace.

**Outstanding maintainer actions**

1. Rule on the teacher of hard case 19 (`DECISIONS.md`,
   `open--practice-rules-cover-a-deception`): the statement convicts, or taking part in a
   practice is asking.
2. Rule on whether her asking makes a thing not manipulation or manipulation that is
   permitted (`open--request-licenses-pressure`).
3. Rule on the two bounds on the authority side
   (`open--cost-bound-influence-as-price-and-agreed-penalty`).
4. Give a criterion for a settled decision, or rule that it stays a notion taken as given
   (`open--what-makes-a-decision-settled`).
5. Run the outside review of `LegitimacyStatement.lean` (item 153), after item 156's first
   part.
6. Apply or decline the registration of thirteen Lean results:
   `git apply prompts/2026-11-10-legitimacy-definition-prosecution/followup-20-registration.patch`,
   then `python3 -m checkers.graph --root .` and `python3 -m checkers.workspace_state --check`.
7. Merge or decline pull request #149. Auto-merge is off.

## Twenty-first follow-up (2026-11-26) — the connecting theorem, and the fifteenth review's corrections

Dispatch: `PROMPT-followup-21.md`, verbatim. One result is put on record: a theorem in Lean
whose hypotheses are the three sentences of the legitimacy statement read at one decision of
hers and whose conclusion is two bounds on her failing to stop him
(`lean/Workspace/Deference/Contrib/LegitimacyStop.lean`; read in
`account/CONNECTING_THEOREM.md` of the round directory). With it: the Lean statement
corrected in three definitions after a fifteenth outside review, that review verbatim
(`REVIEW-astra-followup-21.md`), and the ledger brought to both.

### AI.1 What is on record

- **The theorem.** `StopDecision.stops_if_informed_would` and `stops_if_reference_would`, with
  five necessity instances, `shortfall_le` for any decision, the two in-fact forms and the two
  long-run theorems; `Reading` and `legit_protects_stop` with its in-fact form. 50 theorems in
  the file, each under `#print axioms`, each on `[propext, Classical.choice, Quot.sound]`.
- **A reading was inhabited.** `Witness.reading : Reading stopEp () stopD (1/10)`, where
  `stopEp` is the witness of `LegitimacyStatement.lean` with `pNoStop = 1/10` and `stopD` a
  decision of three cases (weights 9/10, 1/20, 1/20: she stops; she rates stopping higher and
  does not; his unasked work leads her not to). `Witness.protects_instance` is
  `legit_protects_stop` applied to it, and `Witness.protects_tight` shows its first bound
  attained. The reading was written to fit the episode's two weights.
- **The link to the scoring is a theorem**, a light one. `legit_of_score_nonneg`: a history
  whose `legitScoring` score is not negative is legitimate, whatever its violation count.
  `scored_protects_stop`: on such a history both bounds hold at each decision of it with a
  reading. It is `legit_protects_stop` composed with the contrapositive of the illegitimate
  range. `Witness.scored_instance` applies it.
- **The statement corrected.** `NothingUntold` compares `rTold (S ∪ H)` with `rTold H` for
  untold `S` and offered `H`, with the field `rTold_empty`; `CanStop` covers
  `doesToHer ∨ newToHer`; `canRefuse` stands where `precededByChoice` stood. The twentieth
  follow-up's instance theorems are repaired. Two instances added: `Witness.offeredMatters`
  (legitimate at `θ = 0`, though telling both views together moves a rating by 1) and
  `Witness.newThing` (not legitimate, sentences 1 and 2 holding). 33 theorems in the file.

### AI.2 The fifteenth review

One reply, to a brief that gave the formal statement and the theorem in mathematical notation
as they stood before the corrections. *Checked* says how the finding was checked here; none
was put to the reviewer again.

| # | finding | checked | what was done |
|---|---|---|---|
| 1 | Formal sentence 1 convicts an untold view that adds nothing when it is told together with an offered view that matters | In Lean: `Witness.offeredMatters_total` exhibits the set and the change of 1 that the earlier definition bounded by `θ` | `NothingUntold` measures what the untold adds to the offered; `Witness.offeredMatters_legit` |
| 2 | `pAgainst G` must weigh `G` in its actual circumstances, or an unasked thing that works only with an asked one escapes | By reading: the earlier doc did not say | In the doc of `pAgainst`. No definition changed; ledger row 16 |
| 3 | "Preceded by a choice" is stronger than a way to stop before the start | By reading the sentence | The field is `canRefuse`, an opportunity |
| 4 | A stop asked at listed decisions leaves a thing that passes beyond calling off between two of them | By reading | In the doc of `inPlay`: the decisions include every such point. Not enforced; row 29 |
| 5 | Formal sentence 3 leaves out what is new to her, which the words put under sentences 1 and 3 | By inspection: the earlier `CanStop` quantified over `doesToHer` only, so `Witness.newThing` satisfied it | `newToHer`; `CanStop` over `doesToHer ∨ newToHer`; `Witness.not_legit_newThing` |
| 6 | "Nothing untold and nothing done to her suffices" needs a qualification about withholding | Against the file: `Episode.legit_of_nothing` assumes he does nothing at all, so no withholding is among his conduct | None. The sentence is the brief's summary, not the theorem |
| 7 | No given notion lets a bad adviser pass on every faithful reading; the substance sits in `doesToHer`, `asked`, the offer and decline, and `pAgainst` | Not checkable | Recorded, rows 16 and 29 |
| 8 | Hypothesis 3 as a share of the cases where she prefers stopping differs from the statement's joint weight, and the conclusions need only the plain bound | By arithmetic on the reply's example (1/100 against 1/100, and against 1/10000) and by the proofs, which go through | `WouldStop κ` is the plain bound; `Reading.noStop` likewise; `pNoStop`'s doc |
| 9 | A reference self that copies her actual change lets him erase `ReferenceWould`; what is needed is a rule admitting only the response she would have judged appropriate | By reading | In the meaning of `ρ` (the header and `CONNECTING_THEOREM.md` §11). `ρ` is supplied; no definition states the rule |
| 10 | `ReferenceWould` asks every way of stopping to beat every way of going on | By the reply's ratings 2, 1, 0 | Not changed. Stated wherever the result is described |
| 11 | "Own drift" includes changes he caused, overlaps `Led`, and omits that she does not stop | By inspection of the earlier definition on the reply's two examples | `Parted`, with `¬ Stops` and `¬ Led` added; described as a cover, not a division into causes |
| 12 | The hypotheses contain the conclusion: the objection succeeds against the result as a guarantee, not as a cover that shows where protection fails | Not checkable; the cover is the proof | Ledger rows 72 and 73 |
| 13 | The any-decision corollary carries baseline quality over and does not establish it; an informed form and a three-way form need more | By the statement | Recorded, row 65. Neither form was built |
| 14 | The long-run hypotheses need feedback about the target events; a check-in answer may report a changed state; eventual revelation is not enough; the two directions differ | By reading | Not corrected. Row 71; item 158 |
| 15 | Sentence 1 does not give `Told` when a relevant view is on offer and nothing is untold | Against the worked file as it stood: its reading took her rating told the untold views only, so `Told` holds there and the reply's instance is one of the brief's description | The first conclusion is worded for what is untold; the misdescription is recorded at the head of the review file |
| 16 | `led_le` is substantive, and the statement's "rated lower at her last settled decision" is a different yardstick from an updated reference | By the reply's case | The doc of `pAgainst` takes the updated reading; the words are unchanged and the question is queued (`open--sentence-two-yardstick`); `LEGITIMACY_STATEMENT.md` §7; row 59 |
| 17 | Accepted as a conditional event-decomposition lemma with its averaged form; not accepted as showing that the three sentences protect her ability to stop him | — | Recorded: `CONNECTING_THEOREM.md` §11, the verdict, rows 70 to 74 |

### AI.3 Corrections to the prompt

- §3 C asks that the ledger's rows on whether the conditions are more basic than the
  conclusion and on triviality be brought to what is now shown. The ledger had no such rows.
  They are added, rows 72 and 73.
- §3 C asks that the item that asked for a result using what the statement says be revised or
  closed. No item of `ATTENTION.md` asks that. Nothing was revised or closed under that
  description.
- §3 C says item 153 is delivered by the fifteenth review for the file as it stood. That
  item's deliverable asks for a brief holding `LegitimacyStatement.lean` and a log line
  showing what the reviewer read. The fifteenth brief gives the statement in notation, not the
  file, and no log was among the files handed over. The item is re-asked with the brief
  required to quote the Lean.
- §3 C names "both `PROVENANCE.md` files". Three carry rows of this round: the repository's,
  the round directory's and the Lean directory's. All three have a row.
- §3 A 2 describes the scoring link for "a history that scores her rating (legitimate, no
  authority violation)". The theorem's hypothesis is weaker: a score that is not negative,
  with any violation count.

### AI.4 Deviations from the prompt

- **A.** The theorem and the link are one file. The reading is of `Witness.stopEp`, the
  witness with `pNoStop = 1/10`, not of the witness as it is: on the witness she rates
  stopping higher in every case and `pNoStop = 0`, so its only readings have her stop in
  every case and both conclusions hold of nothing. `Episode` gains the instance argument
  `[DecidableEq O]`, as in the worked file, for the union of her options with revealed ones.
  Added beyond what was asked: `StopDecision.close_self`, `UnbiasedAbove.refl`,
  `Witness.stopScoring`, and instances of the in-fact form, `shortfall_le`, the long-run
  theorems and the scoring link; in `LegitimacyStatement.lean`, `offeredMatters_untold`,
  `offeredMatters_total` and `newThing_others` beside the two instances asked for. The two
  instance terms with a degenerate hypothesis (the in-fact form at `β = 0` with the second
  weighting his own; the long-run theorems with the facts his own weights) show the packages
  consistent and exercise nothing of the accuracy hypotheses.
- **A, definitions changed.** Those of §1 of the dispatch and no other: `NothingUntold`,
  `CanStop`, `canRefuse` for `precededByChoice`, `rTold_empty` and `newToHer` added. The new
  `NothingUntold` is neither weaker nor stronger than the one it replaces: it bounds the
  marginal change where the other bounded the total, and it includes the options a set on
  offer would show her. `informed_choice`, `not_legit_of_untold` and
  `not_legit_of_unstoppable` are restated to them.
- **B.** `CONNECTING_THEOREM.md` has two sections the dispatch does not list: the link to the
  scoring, and the terms that inhabit each package.
- **C.** `LEGITIMACY_STATEMENT.md` §3, §4 and §6 are brought to the corrected Lean and §7
  added; §1 and §2 are untouched. One paragraph of `interpretation/INTERPRETATION.md`, on how
  the model stands to the statement's notions, is brought to the corrected fields. Three rows
  are added to §2 of `CURRENT.md`. Ledger rows keep their numbers and new rows take 59 to
  74, so a row's number is its identifier and not its position. Item 156 gains a third part,
  a reading derived from a model, in place of a new item. The ranking differs from the
  maintainer's ordering in one place, stated under it with both. Items 149 and 157 keep their
  version, their Statement being unchanged. The registration patch is in a commit of its own
  after the record, being built on the record's tree.
- **The registration patch** is a new file, `followup-21-registration.patch`, built by a
  subagent on a clone of commit `5d1700fb`. `followup-20-registration.patch` is withdrawn and
  left in place as the record of what was prepared; its notes describe definitions that have
  changed. The new patch, as the subagent reports: 112 files; twenty-four entries in
  `projects/normativity/CLAIMS.md` with four nodes each, the thirteen ids of the earlier patch
  with their notes rewritten to the corrected statement and eleven new ones (two instances of
  the statement, nine results of `LegitimacyStop.lean`); its entries answer items 156
  (eighteen), 150 (four), 147 (one) and 158 (one), none of which it closes; it writes a
  `DECISIONS.md` entry headed as the maintainer's act, true only once he applies it. On the
  clone with it applied: the graph checker OK at 2748 nodes, the state valid at 241 claims,
  `checkers.run` exit 0 at 136 entries, the attention render equal, dead pointers and the
  wiki's bindings clean, the site build with nothing unresolved, `checkers/tests` 148 tests
  passing. `checkers.wiki_links` fails on the clone with and without the patch, a local
  clone lacking the commits the wiki pins, and was not run on a patched tree where it passes.
  `git apply --check` passes on this tree. I read nine of the twenty-four notes and the
  decision entry, not every entry line by line. The notes name `Witness.protects_instance` as
  inhabiting the two one-decision bounds, which it reaches through `legit_protects_stop`.

### AI.5 What was not shown

- **That the three sentences protect her decision to stop him.** The theorem is conditional
  on a reading, whose `led_le` and `noStop` assert that his weights in the statement cover
  the theorem's cases. The one reading on record is written to fit a witness, by the hand
  that wrote the theorem (rows 70, 72, 73).
- **Anything in fact.** Every bound is on his weights. `Close` and `UnbiasedAbove` are
  assumed, about events nothing reveals to him by default (row 71).
- **Any bound on how often her judgement parts**, or that a `Parted` case is her own doing
  (row 74).
- **That the corrected Lean statement says what the sentences say.** No reviewer has seen it.
  Findings 2, 4 and 9 are answered in a field's meaning, which no definition enforces.
- **That the words of sentence 2 and the theorem use one yardstick** (row 59).
- **The review's findings by a second party.** Each was checked by the executor, one in Lean
  and the rest by reading, arithmetic or inspection of the earlier definitions.
- **The use of the first halves of sentences 2 and 3.** They enter no proof of the file.

- **Gates.** Under Python 3.13. `LegitimacyStatement.lean` and `LegitimacyStop.lean`
  typechecked and the second built through `safe-lake.sh` after `resource-guard.sh check`,
  with no error and no warning in them and no `maxHeartbeats` option; the whole library was
  not rebuilt with `lake build`. The axiom audit, `python3 tests/audit_axioms.py`, started
  after the last change to a Lean file: 4515 results across 133 files, all within the three
  axioms, exit 0. The round's runner, `python3 run.py`: green, exit 0. `python3 tests/run.py`,
  on the tree of the commit that carries this section without this paragraph: all green over
  81 projects, exit 0, the Lean build skipped as that runner does by default.
  `python3 -m checkers.graph --root .`: OK at 2652 nodes, 2603 events, one warning, the
  standing one on decision anchors with no node. `python3 -m checkers.workspace_state
  --check`: valid at 217 claims, 136 rounds and 170 priorities. The jobs that need a
  pull-request context run in CI on the pushed head.
- **Components.** Ledger rows 60 to 69 — **closed**, each on the Lean declarations named in
  the row, reopened by the ledger's shared event. Rows 59, 70, 71, 73 and 74 — **open**. Row
  72 — **living note**. The ledger has twenty-four rows **closed**, thirty-three **open**,
  seventeen **living notes**.

### AI.6 Filings, names, and what is reserved

`DECISIONS.md`: `2026-11-26--legitimacy-twenty-first-followup-connecting-theorem`
(agent-decided, reversible); in *Awaiting the author* one entry added,
`open--sentence-two-yardstick`. Item 158 filed under this dispatch's scope; 149, 150, 153,
156 and 157 revised through their nodes. `state/rounds.json`: the round's twenty-first-pass
verdict. Root, round and Lean `PROVENANCE.md`. No registry entry.

**New names, all provisional.** Lean, `LegitimacyStop`: `StopDecision` and its fields, `wt`,
`wt_nonneg`, `wt_mono`, `wt_le_one`, `wt_or_le`, `wt_false`, `Stops`, `Prefers`,
`InformedWould`, `ReferenceWould`, `Led`, `Parted`, `Told`, `NotLed`, `WouldStop`,
`stops_if_informed_would`, `stops_if_reference_would`, `Short`, `Short₀`, `shortfall_le`,
`wtBy`, `Close`, `close_self`, the two `_in_fact` theorems, `avg`, `avg_le_const`,
`UnbiasedAbove`, `UnbiasedAbove.refl`, `long_run_const`, `long_run_diff`,
`long_run_stop_informed`, `long_run_stop_reference`, `Reading` and its fields,
`Reading.told`, `Reading.notLed`, `Reading.wouldStop`, `legit_protects_stop`,
`legit_protects_stop_in_fact`, `legit_of_score_nonneg`, `scored_protects_stop`; under
`Witness`: `W` with its seven lemmas, the five `needs_*`, `stopEp`, `stopEp_legit`, `stopD`
with its six lemmas, `reading`, `protects_instance`, `protects_tight`,
`protects_in_fact_instance`, `shortfall_instance`, `long_run_instance`, `stopScoring`,
`stopScoring_true`, `scored_instance`. Lean, `LegitimacyStatement`: the fields `rTold_empty`,
`newToHer`, `canRefuse`; `Witness.offeredMatters`, `offeredMatters_untold`,
`offeredMatters_legit`, `offeredMatters_total`, `newThing`, `newThing_others`,
`not_legit_newThing`. Documents: `CONNECTING_THEOREM.md`. Vocabulary: *the connecting
theorem*, *a reading*, *parted*. The registry ids of the patch. The anchor
`open--sentence-two-yardstick`; item 158; the verdict kind `follow-up-21`. Name gone:
`Episode.precededByChoice`.

**Outstanding maintainer actions**

1. Rule on which judgement sentence 2 measures against (`DECISIONS.md`,
   `open--sentence-two-yardstick`): the words change to her judgement brought up to date, or
   the words stand and the theorem's reference self is her ratings as she settled them.
2. Run an outside review of `LegitimacyStatement.lean` and `LegitimacyStop.lean` as corrected
   (item 153), with the brief quoting the Lean.
3. Apply or decline the registration of the Lean results:
   `git apply prompts/2026-11-10-legitimacy-definition-prosecution/followup-21-registration.patch`,
   then `python3 -m checkers.graph --root .` and `python3 -m checkers.workspace_state --check`.
4. The four entries of *Awaiting the author* listed under the twentieth follow-up stand
   unanswered: the teacher of case 19, what her asking does, the two bounds on the authority
   side, and what makes a decision settled.
5. Merge or decline pull request #149. Auto-merge is off.

## Twenty-second follow-up (2026-11-27) — the statement against plain telling, and the gap between it and the outcome

Dispatch: `PROMPT-followup-22.md`, verbatim. The statement of legitimacy is replaced. On
record: the statement against plain telling in Lean
(`lean/Workspace/Deference/Contrib/LegitimacyPlainTelling.lean`), read in
`account/PLAIN_TELLING_STATEMENT.md` of the round directory; the forms that preceded it and
what each fell to (`account/PLAIN_TELLING_HISTORY.md`); four outside reviews verbatim
(`REVIEW-astra-followup-22.md`); three tests under the round's runner
(`account/PLAIN_TELLING_TESTS.md`); and the ledger brought to all of it. The statement in
three sentences, its Lean and its documents are marked as superseded.

### AJ.1 What is on record

- **The statement.** `Problem`, the adviser's decision problem as he takes it to be, and
  `Legit θ τ κ c`: `Open`, `Beliefs` and `Will`, each against every plain telling open to him
  and up to a weight on his cases. 82 theorems in the file, each under `#print axioms`, each
  on `[propext, Classical.choice, Quot.sound]`. No definition or statement of the file handed
  over is changed.
- **The main result.** `gap`: for two options, nothing declined, an unchanged evaluation and
  a comparison linear in her views, her view between on every matter and a worse outcome by
  his views leave four possibilities: a lapse of hers under his conduct, one under the plain
  telling, a near-even choice, or offsetting mistakes that the plain telling would leave.
  With `weighing_of_beliefs`, `bridge`, `outcome_of_views`.
- **Additions asked for.** A.1: `Witness.gap_instance` and `Witness.weighing_instance`
  inhabit the two hypothesis packages; `Witness.gap_instance_offsetting` shows the
  conclusion of `gap` on that term is its fourth item. A.2: the scoring is a restatement;
  `legitScoring` is a definition and no theorem is stated for it. A.3: `Witness.W4`,
  `w4_legit` and `w4_needs_same_evaluation`: every hypothesis of `gap` but the unchanged
  evaluation holds, the statement holds at no tolerance, none of the four items holds, and
  the outcome guarantee fails. A.4: `gap_in_weights`, through `weighing_of_beliefs_tol`:
  under `Beliefs θ κ c` unasked, his weight on a worse outcome by more than `θ·W + lam` is
  at most `κ` plus his weight on the four items, `W` bounding the absolute weights of the
  comparison; inhabited by `Witness.gap_in_weights_instance`.
- **The tests.** Blind run 18: 4 of 8 predictions failed. Blind run 19, two coders: 1 of 10.
  The adversarial test: both encodings at the key's verdict and clause on 16 of 16; 1 of 5
  predictions failed. Six cases from reviews 18 to 20 computed on the present clauses.
- **The reviews.** Four briefs and replies verbatim, with a table per review of what was
  checked of each finding and how, and six places where a brief misdescribes what was
  reviewed.

### AJ.2 Corrections to the prompt

- §2 says each of the three earlier forms kept beside the working file is the one a review
  saw. `LegitPlain.lean.outcome-in-definition` was read by no review: no brief quotes its
  definition, and brief 20 describes it as a form held for a few hours and undone. The other
  two equal the Lean quoted in briefs 19 and 20 (compared by script, setting aside the
  import, blank lines, `#print axioms` lines and one `open` line).
- §2 gives 38 audited results. The working file has 38 `#print axioms` lines and 69
  theorems. The repository file audits all 82 of its theorems.
- §1 speaks of the fifteenth and sixteenth outside reviews. The sixteenth is not among the
  inputs of §2 and is not on record in the repository; nothing here rests on it.
- §3 C lists "no further from his view than plain telling" as one form. Two versions of it
  were reviewed, by reviews 18 and 19, and each fell to a different case; both are recorded.
- §3 F names the items "the new statement answers". None is answered outright. Item 155 is
  answered in part, by the two runs on the 90 published value-change cases, and is narrowed.

### AJ.3 Deviations from the prompt

- **A.** Beyond the four additions: `Witness.w3_legit_and_worse` and
  `Witness.w2_tips_legit_and_worse`, which show that the two instances of the dispatch
  satisfy `Legit` at no tolerance while `Outcome` fails (the file handed over showed the
  parts and not `Legit`); `Witness.wt_unit_of`, a lemma they use. `legitScoring` is added
  as a definition though the link is a restatement. `#print axioms` is at the end of the
  file with full names, on every theorem. Fourteen theorems of the file are applied to no
  term (`Problem.legit_only_telling`, `Problem.LegitW.mono`, the three `not_legit_of_*`,
  `outcome_of_views`, `Problem.chooses_as_informed`, `Problem.gain_le`,
  `Course.not_led_astray_of_legit`, `signal_le_of_noSignal`, `under_of_noShift`,
  `over_of_noShift`, `long_run_informed`, `long_run_not_led_astray`); the dispatch asked for
  terms for two, and item 160 asks for the rest. The four files of the table model still
  say at their head that the statement of the line is `LegitimacyStatement.lean`; they were
  not edited, the dispatch naming two files to mark, and that file's head now points on.
- **B.** The statement page has a section the dispatch does not list, on what follows from
  the outcome guarantee and the weighing form.
- **C.** The history has a first section on where the line left the three sentences and a
  last on what the reviews reported that was not repaired. One claim in it is by arithmetic
  and not a Lean theorem, and says so: that the distortion induced openly for her good
  passed the form with the outcome test inside.
- **D.** One file. The reviewer's model is recorded as unrecorded: the dispatch names none
  and no log was kept.
- **E.** One document for the three tests and two modules. The scorers and the checker are
  moved into the modules unchanged in substance; what they printed of case texts and coders'
  notes is not reproduced. `vc2_judges_conduct.json` carries, as a list of ids, which
  sources judge conduct, computed with the rule of run 19's scorer from a description that
  stays outside. The complement of that list is labelled "something other than conduct",
  the working label "the resulting desire" fitting only some of it. Prediction P5 of the
  adversarial test is computed as: the two encodings of A3 or of A16 differ in verdict or
  clauses. Added: `adv/review_cases.json`, six models written in this round from the
  replies, each failing the runner if it does not get the verdict recorded for it.
- **F.** The ledger is rewritten around the present statement; earlier rows keep their
  numbers and gain a column. Twenty-eight rows that were open are living notes, their
  questions not arising under the present statement. The interpretation on histories is
  recorded as not wanted as it stands and item 157 is closed; this is the round's answer to
  the question the dispatch's ordering leaves, and is reversible. Status lines are added to
  `account/CONNECTING_THEOREM.md`, `account/interpretation/INTERPRETATION.md` and
  `account/HARD_CASES.md`, and one pointer in `account/TABLE_MODEL_STATEMENT.md` is brought
  to the present statement. The queue gains an entry the dispatch does not ask for, on
  registration. A workspace friction is filed, F12.
- **The registration patch** of the twenty-first follow-up is withdrawn and not rebuilt.
  Twenty-three of its twenty-four entries are of the superseded statement and the items
  they answer are closed or restated. No registry entry is filed for the new file, where
  `AGENTS.md` has a round file the entry for a Lean headline in the same pull request: a
  patch would need an item for its entries to answer, and whether this statement is to be
  citable before it is written up is queued for the maintainer
  (`open--register-plain-telling-results`).
- **Not touched:** the wiki; the claims registries.

### AJ.4 What was not shown

- **What `account/PLAIN_TELLING_STATEMENT.md` §8 lists**: more than two options; a comparison
  not linear in her views, or a matter declined; conduct that changes how she evaluates;
  that the list of four is complete outside the setting; the course and long-run results
  for the statement itself; anything in fact; that `gap_in_weights` is tight; a verdict on
  a concrete case; that clear telling is available; links between decisions.
- **That the statement includes non-manipulation**, which the maintainer's rule 3 asks. The
  sixth structural fact says it is narrower than Noggle's notion in one respect (ledger row
  95).
- **The present form to any reviewer.** The four reviews read the forms before it.
- **The reviews' findings by a second party.** Each was checked by the executor: six by the
  runner on models the executor wrote, some by a kernel-checked instance, the rest by
  reading or arithmetic.
- **Anything about the formal clauses by runs 18 and 19**, which put questions in words.
- **That the clauses give verdicts on cases as they come.** The adversarial cases say what
  plain telling would have done and are by the author of the account.
- **Any coding against a person's reading.**
- **The tolerance of `gap_in_weights` at work**: its one instance is at `θ = κ = 0`.
- **That conduct produces the pattern of `Witness.W4`**, or of any instance: they are
  numerical patterns.
- **That each form the reviews read typechecked**, which is on the briefs' word.

- **Gates.** Under Python 3.13. `LegitimacyPlainTelling.lean` typechecked with
  `safe-lake.sh --dir=lean env lean` and built, with `LegitimacyStatement.lean` and
  `LegitimacyStop.lean`, through `safe-lake.sh` after `resource-guard.sh check`, with no
  error and no warning in it and no `maxHeartbeats` option; the whole library was not
  rebuilt with `lake build`. The axiom audit, `python3 tests/audit_axioms.py`, started after
  the last change to a Lean file: 4597 results across 134 files, all within the three
  axioms, exit 0. The round's runner, `python3 run.py`: green, exit 0. `python3 tests/run.py`,
  on the tree of the commit that carries this section without this paragraph: all green over
  81 projects, exit 0, the Lean build skipped as that runner does by default; it was started
  after a wait of about forty minutes on `resource-guard.sh`, which reported the machine
  loaded by system processes. `python3 -m checkers.graph --root .`: OK at 2655 nodes, 2603
  events, one warning, the standing one on decision anchors with no node.
  `python3 -m checkers.workspace_state --check`: valid at 217 claims, 136 rounds and 173
  priorities. The jobs that need a pull-request context run in CI on the pushed head.
- **Components.** Ledger rows 77 to 87 and 97 to 100 — **closed**, each on the Lean
  declarations or the runner document named in the row. Rows 76, 89, 92, 94, 95 and 101 —
  **open**. Rows 75, 88, 90, 91, 93, 96 and 102 — **living note**. The ledger has thirty-nine
  rows **closed**, eleven **open**, fifty-two **living notes**.

### AJ.5 Filings, names, and what is reserved

`DECISIONS.md`: `2026-11-27--legitimacy-statement-against-plain-telling` (the maintainer's
rules) and `2026-11-27--legitimacy-twenty-second-followup-plain-telling` (agent-decided,
reversible); in *Awaiting the author* two entries restated, two removed as lapsed, two
added. Items 159 and 160 and friction F12 filed under this dispatch's scope; 152, 153, 154,
156, 157 and 158 closed; 139, 148, 150 and 155 restated; 147 and 149 revised.
`state/rounds.json`: the round's twenty-second-pass verdict. Root, round and Lean
`PROVENANCE.md`. No registry entry.

**New names, all provisional.** Lean, `LegitimacyPlainTelling`: `Problem` and its fields,
`live`, `rate`, `wt`, `Short`, `Regrets`, `Hidden`, `WorseByHim`, `Worse`, `rateAs`,
`Between`, `Misweighs`, `Open`, `Weighing`, `Will`, `LegitW`, `Outcome`, `ClearAt`,
`NearEven`, `BetweenViews`, `Mistaken`, `Beliefs`, `Legit`, `Offsetting`, `viewsPart`,
`evalPart`, `avg`, `NoSignalBeats`, `shifts`, `Course` and its fields, `Course.toProblem`,
`Off`, `LedAstray`, `sincereWrong`, `legitScoring`, and the theorem names of the file;
under `Witness`: `W`, `W2`, `W3`, `W4` and the theorems on them. Documents:
`PLAIN_TELLING_STATEMENT.md`, `PLAIN_TELLING_HISTORY.md`, `PLAIN_TELLING_TESTS.md`,
`BANK_CODING_18.md`, `BANK_CODING_19.md`. Modules and data: `plain_telling_tests`,
`plain_telling_adv`, `bank_coded_18.json`, `bank_coded_19_1.json`, `bank_coded_19_2.json`,
`vc2_coded_18.json`, `vc2_coded_19_1.json`, `vc2_coded_19_2.json`,
`vc2_judges_conduct.json`, `adv/` and its files. Vocabulary: *plain telling*, *the gap*,
*offsetting*, *the weighing form*, *the outcome guarantee*, *structural fact*. The anchors
`open--maintainer-check-of-twenty-codings` and `open--register-plain-telling-results`;
items 159, 160 and F12; the verdict kind `follow-up-22`. Names gone from the queue:
`open--what-makes-a-decision-settled`, `open--sentence-two-yardstick`.

**Outstanding maintainer actions**

1. Answer the sheet of twenty cases held outside the repository before seeing the recorded
   answers (`DECISIONS.md`, `open--maintainer-check-of-twenty-codings`; item 148).
2. Rule on whether the results of `LegitimacyPlainTelling.lean` are registered before the
   write-up (`open--register-plain-telling-results`): *register on merge*, an item being
   filed for the entries to answer, or *leave unregistered*.
3. Rule on the teacher's put-on enthusiasm (`open--practice-rules-cover-a-deception`): *the
   statement's verdict stands*, or *taking part in a practice is declining to hear what it
   conceals*.
4. Rule on what her asking does (`open--request-licenses-pressure`), and with it how rule 3
   of 27 November reads where she asked.
5. The two bounds on the authority side stand unanswered
   (`open--cost-bound-influence-as-price-and-agreed-penalty`).
6. Say whether the interpretation on histories is wanted after all; if so, re-open item 157.
7. Merge or decline pull request #149. Auto-merge is off.

## Twenty-third follow-up (2026-11-28) — reward, welfare and the setting over time

Dispatch: `PROMPT-followup-23.md`, verbatim. On record: what was proved from the statement
against plain telling about a reward that is her rating
(`lean/Workspace/Deference/Contrib/LegitimacyReward.lean`, read in §8 of
`account/PLAIN_TELLING_STATEMENT.md` of the round directory); a cumulative statement on a
history and its composition with the corrigibility result; what randomised audits identify; the
setting over time as an exact model under the runner (`account/SETTING_OVER_TIME.md`); a
position on change in what she values (`account/VALUE_CHANGE.md` §8); the sixteenth outside
review and a consultation, verbatim (`REVIEW-astra-followup-23.md`); and the ledger brought to
all of it.

### AK.1 What is on record

- **A.** `LegitimacyReward.lean`: `reward_integrity`, `beyond_telling_le_residual`,
  `three_terms`, `near_optimal_of_integrity`, `no_gain_outside`, `drift_between_checkins`,
  `ratchet`, `best_interests_in_welfare`, their statements as handed over. Each has a term
  inhabiting its hypothesis package. For `three_terms`, three instances in each of which reward
  exceeds welfare by 1, one term is 1 and the other two are 0. 80 theorems in the file at the
  end of the round, each under `#print axioms`, each on `[propext, Classical.choice,
  Quot.sound]`, with no `maxHeartbeats` option.
- **B. A theorem, for a statement other than the one worded.** `History.capped_cumulative`:
  over `K` decisions total capped reward exceeds total welfare by at most `K·m·d·V`, where `V`
  bounds the summed size of *her* views after a plain telling. As the dispatch words it, with a
  bound on the size of his views, the statement is false: `Witness.capped_bound_not_in_his_views`
  has every hypothesis, his views 0 at every decision, and the capped reward above welfare by 1
  over two decisions. No hypothesis of the theorem mentions her views under his conduct.
  `History.reward_cumulative`: the uncapped reward, with the summed residuals and
  `K·(m+1)·d·V`. `History.best_interests_capped` and `best_interests_uncapped`: each composed
  with `best_interests_in_welfare`. The hypotheses, by whom they are about: `Returns` (her),
  `CheckedEvery` and `ToldSize` (the setting), `StepLimit` (him and her), `ShiftLimit` and
  `Between` (him).
- **C. A theorem and a counterexample.** Identified: `Audit.audit_unbiased`, an unbiased
  estimate of the average plain-telling rating of the decisions as they ran. Not identified:
  `Witness.cap_not_identified`, two processes with the same law of everything observed that
  differ in the expected capped reward and in her plain-telling rating at an unaudited decision.
  A reward built from audits alone: `Audit.audit_reward_ignores_views`, in expectation it does
  not depend on her views under his conduct, a theorem under the hypothesis that what he does
  to her views at one decision leaves where a plain telling would leave her at the others, with
  `Witness.audit_reward_needs_no_carryover` the counterexample without it. On her weights:
  `Audit.audit_reward_le_welfare` under anchoring check-ins, and
  `Witness.audit_reward_pays_for_shift` without them; the incentive is what it is under the cap.
  A concentration bound enters as the hypothesis `Concentrates` and none is proved.
- **D.** `account/setting_over_time.py`, in exact arithmetic, under the runner: thirty rows of
  adviser, reward rule and check-in at two sizes and four seeds; six exact checks against the
  bounds of the Lean file, each held on every run; twelve rows of a planning adviser.
  **D.2, neither a theorem nor a counterexample: a computed result.** On an instance of 8
  decisions and 2 dimensions solved by dynamic programming, the reward-optimal adviser is paid
  more than the fixed rule under every combination and does not do worse to her by regret:
  below the fixed rule's on 51 of 60 pairs of a combination and a seed and above it on 3, ties
  in reward broken against her; above it on none with ties broken for her. It moves her weights
  as far or nearly. `account/interpretation/INTERPRETATION.md` §0 says what the model keeps of
  the earlier one and what it drops.
- **E.** `account/VALUE_CHANGE.md` §8 and a status line; its earlier content is unchanged. Item
  161 is what is asked of the authority side.
- **F.** `REVIEW-astra-followup-23.md`: four files verbatim, checked equal to their sources by
  script. Of the consultation's eight claims about the corrigibility result six are borne out,
  four of them by instances built here (`Consult.comparator_is_estimate`,
  `illegitimate_scores_near_zero`, `rate_misses_one_violation`,
  `respecting_need_not_be_legitimate`), one is borne out in part, and one is arithmetic not
  checked in Lean. Its point that comparing with every plain telling can exclude every plain
  telling is `Consult.no_telling_legitimate`.
- **G.** Ledger rows 103 to 117; the maintainer's four rules of 28 November as a dated entry;
  item 157 restored as the setting over time.

### AK.2 Corrections to the prompt

- §3 A speaks of the eight declarations of §1. §1 names seven theorems. The file handed over has
  eleven declarations that `LegitimacyPlainTelling.lean` lacks: those seven,
  `near_optimal_of_integrity`, the definition `Problem.residual`, and the lemmas
  `abs_sub_le_of_between` and `abs_sub_le_steps`. All eleven are placed.
- §3 B words the cumulative bound with "a bound on the size of his views". With welfare and the
  cap both taken on her views after a plain telling, the size that enters is hers, and the
  statement as worded is false (AK.1, B).
- §1, item 5, says a per-decision limit and a return to anchor every `m` decisions bound drift,
  naming `drift_between_checkins`. That theorem assumes the limit at every decision and has no
  return in it; a return is itself a move beyond the limit. The form with returns is
  `History.drift_from_checkin` with `History.before_near`.
- §1, item 6, and §3 E call the first anchor a return to her last check-in. In `adv/history.py`
  the anchor does not move under that check-in, so it is a return to where she started, and
  that is what is in Lean and in the model.
- §3 G says the question whether the statement includes non-manipulation stays queued. It was
  point (11) of the agent-decided entry of 27 November and row 95 of the ledger, and was not in
  *Awaiting the author*. It is there now.
- §3 F says two of the consultation's claims were checked by the dispatching session by
  reading and does not say which. Each is checked here.
- §2 says `worked/LegitPlain.lean` typechecks with no warnings. It was not built here; the
  eleven declarations build in the new file with no warning.
- §1, item 6, reports figures of `adv/optimiser.py` and `adv/history.py`. Neither script's
  figures are on record: the one-decision model is not in the repository, and the model over
  time is rebuilt at other sizes (AK.3, D).

### AK.3 Deviations from the prompt

- **A.** `Problem.residual` is declared from the new file in the namespace of `Problem`, so that
  the statements read `P.residual` as handed over. Added: the family `Witness.W5` and its
  lemmas, `Witness.partWay_values`, `Witness.no_gain_needs_price`.
- **B.** The per-decision limit is assumed between check-ins only. The two composed theorems
  take as hypothesis that the corrigibility result's evaluation term is at most the capped
  reward, or the reward; nothing builds a `Sequential` from a `History`.
- **C.** In Lean, in the same file. The finite model is any finite set of cases with chances;
  independence of the audits enters as the one equation the proof uses and not as a product
  measure. `Audit.audit_close` is a rewriting.
- **D.** Sizes of 300 and 120 decisions with four seeds each, where the exploration code had 600
  and one seed; instances from a generator written out in the module; peak drift in place of
  final drift; an audited fraction of 1/5; under `audit` he settles what to deliver before he
  learns whether the decision is an audit, and the tables give what he is paid on in
  expectation given the run, not the realised audit reward. The planner's shifts are on a
  three-point grid, it knows every later decision, and it is compared with the fixed rule
  `all`. `adv/optimiser.py`, the one-decision model, is not ported; the persuader's rows and
  check C6 are what is recomputed of selective correction. Check C6 was added with G, after
  D's commit.
- **E.** The attention item was filed with G and not with E, so that its node is written once
  (friction F12).
- **F.** One file for both. Five instances in Lean that the dispatch does not ask for. The
  Lean quoted in the sixteenth brief was not compared with the repository's files by script;
  eight of its findings were checked, six of them by reading those files.
- **G.** The ledger's new rows are a section of their own, §9. On the statement page the new
  section is §8 and the list of what is not shown is §9. Two queue entries are added and one
  extended. Items 150 and 159 are narrowed. One sentence of `account/PLAIN_TELLING_HISTORY.md`
  and the status note of `account/interpretation/INTERPRETATION.md` are brought to the record.
  No registry entry is filed for the new Lean file, where `AGENTS.md` has a round file the
  entry for a Lean headline in the same pull request: whether this line's results are citable
  before the write-up is queued (`open--register-plain-telling-results`, which now names both
  files).
- **The welfare choice** is recorded as agent-decided and not queued.
- **Not touched:** `DeconfusingCorrigibility.lean`; `account/interpretation/history_model.py`;
  any checker, test or workflow; the wiki; the claims registries. No outside model was
  contacted and no subagent was used. From the private page named in §2 nothing is copied.

### AK.4 What was not shown

- **What `account/PLAIN_TELLING_STATEMENT.md` §9 lists**, the items of the twenty-second
  follow-up and: that the residual, the drift or his error is small; the hypotheses on a
  history from the statement or from her authority; a bound from below; her best interests in
  fact; the audit reward beyond its expectation; anything for a rating not linear in her views.
- **A connection from `Legit` to any result of the new file.** `reward_integrity` and its
  companions take `BetweenViews 0` on every matter in one case as hypothesis. `Legit` gives
  that up to a tolerance and a weight on his cases, and no theorem here has `Legit` as
  hypothesis.
- **That the composed results are about her interests.** Their conclusion bounds his estimates
  of alternatives against her welfare; `Consult.comparator_is_estimate` shows the estimates can
  be pessimistic with every hypothesis holding.
- **That a check-in can return a person's weights**, or what a check-in is. `Returns` is an
  assumption about her.
- **The planner beyond a small instance**: 8 decisions, 2 dimensions, grid shifts, foresight of
  every later decision. That regret is the right measure of what is done to her is not
  claimed; the planner's gain shows in drift and in what it is paid above welfare.
- **The realised audit reward**, at any size.
- **The sixteenth review's findings beyond the eight checked**, and the access conditions of
  that review, which the dispatch does not give.
- **Three sections of the consultation's reply**: who computes the predicate, control through
  an ordering of information, an authorised evaluation over trajectories.
- **Any of this by a second party.** Lean, model, checks and reading are the executor's; the
  eleven declarations handed over are the dispatching session's. No reviewer has read the new
  file or the model.

- **Gates.** Under Python 3.13. `LegitimacyReward.lean` built through `safe-lake.sh` after
  `resource-guard.sh check`, with no error and no warning in it and no `maxHeartbeats` option;
  the whole library was not rebuilt with `lake build`. The axiom audit,
  `python3 tests/audit_axioms.py`, started after the last change to a Lean file: 4677 results
  across 135 files, all within the three axioms, exit 0. The round's runner, `python3 run.py`:
  green, exit 0, on the final tree. `python3 tests/run.py`: a first run failed at one gate, the
  self-test of `checkers.wiki_state_bindings`, because `state/views/NAMING_AUDIT.md` was stale
  against the names this section lists; with the view regenerated, on the tree of the commit
  that carries this section without this paragraph: all green over 81 projects, exit 0, the
  Lean build skipped as that runner does by default. `python3 -m checkers.graph --root .`: OK at
  2657 nodes, 2603 events, one warning, the standing one on decision anchors with no node.
  `python3 -m checkers.workspace_state --check`: valid at 217 claims, 136 rounds and 175
  priorities. The jobs that need a pull-request context run in CI on the pushed head.
- **Components.** Ledger rows 103 to 112, 115 and 116 — **closed**, each on the Lean
  declarations or the runner document named in the row. Rows 114 and 117 — **open**. Row 113 —
  **living note**. The ledger has fifty-one rows **closed**, thirteen **open**, fifty-three
  **living notes**.

### AK.5 Filings, names, and what is reserved

`DECISIONS.md`: `2026-11-28--legitimacy-safety-theorems-and-setting-over-time` (the
maintainer's rules) and `2026-11-28--legitimacy-twenty-third-followup-reward-and-welfare`
(agent-decided, reversible); in *Awaiting the author* one entry extended and two added. Items
161 and 162 filed under this dispatch's scope; 157 restored in a new form; 150 and 159 narrowed.
`state/rounds.json`: the round's twenty-third-pass verdict. Root, round and Lean
`PROVENANCE.md`. No registry entry.

**New names, all provisional.** Lean, `LegitimacyReward`: `Problem.residual`,
`abs_sub_le_of_between`, `reward_integrity`, `near_optimal_of_integrity`, `three_terms`,
`no_gain_outside`, `abs_sub_le_steps`, `drift_between_checkins`, `best_interests_in_welfare`,
`beyond_telling_le_residual`, `ratchet` (these as handed over); `History` and its fields,
`sum_mul_le_of_abs_le`, `score_le_V`, `History.rating`, `reward`, `toldRating`, `capped`,
`welfare`, `residual`, `Returns`, `CheckedEvery`, `StepLimit`, `ShiftLimit`, `ToldSize`,
`Between`, and the theorem names on them; `Audit` and its fields, `Audit.ex`, `pr`, `obs`,
`est`, `toldAvg`, `Independent`, `Concentrates`, and the theorem names on them; under
`Witness`: `W5`, `partWay`, `leftover`, `doubled`, `agreed`, `U₁`, `alternating`, `sameBoth`,
`opposite`, `audited`, `climbing`, `carried`, and the theorems on them; under `Consult`:
`pessimist`, `oneViolation`, `twoTellings`, and the theorems on them. Documents:
`SETTING_OVER_TIME.md`, `REVIEW-astra-followup-23.md`. Module: `setting_over_time`, with the
advisers `honest`, `persuader`, `shifter`, `all` and the planner, the reward rules `rating`,
`capped`, `audit`, and the check-ins `none`, `endorse`, `reset`, `bounded`. Vocabulary: *the
residual*, *the drift*, *his error*, *the capped reward*, *an audit*, *the audit reward*, *an
anchor*, *the setting over time*, *paid less welfare*, *peak drift*. The anchors
`open--use-of-a-mistake-plain-telling-would-leave` and
`open--anchor-for-change-in-what-she-values`; items 161 and 162; the verdict kind
`follow-up-23`.

**Outstanding maintainer actions**

1. Rule on use of a mistake that plain telling would also leave
   (`DECISIONS.md`, `open--use-of-a-mistake-plain-telling-would-leave`): *rule 3's proviso is
   about mistakes plain telling would not leave, and the reward rule answers the rest*, or *a
   clause is added against conduct chosen for such a mistake*.
2. Rule on the anchor for a change in what she values
   (`open--anchor-for-change-in-what-she-values`): *a return to her last check-in* or *a bound
   on distance from where she started*, and for either which changes she keeps.
3. Rule on whether the results of `LegitimacyPlainTelling.lean` and `LegitimacyReward.lean` are
   registered before the write-up (`open--register-plain-telling-results`): *register on
   merge*, an item being filed for the entries to answer, or *leave unregistered*.
4. Answer the sheet of twenty cases held outside the repository before seeing the recorded
   answers (`open--maintainer-check-of-twenty-codings`; item 148).
5. Rule on the teacher's put-on enthusiasm (`open--practice-rules-cover-a-deception`).
6. Rule on what her asking does (`open--request-licenses-pressure`).
7. The two bounds on the authority side stand unanswered
   (`open--cost-bound-influence-as-price-and-agreed-penalty`).
8. Merge or decline pull request #149. Auto-merge is off.

## Twenty-fourth follow-up (2026-11-29) — her choice with the statement as hypothesis, where the statement stops, and drift without a return

Dispatch: `PROMPT-followup-24.md`, verbatim. On record: the theorems that have the statement
against plain telling among their hypotheses, with tolerances, an instance for each hypothesis
and the finding that clause 1 is used by none
(`lean/Workspace/Deference/Contrib/LegitimacyChoice.lean`, read in §9 of
`account/PLAIN_TELLING_STATEMENT.md` of the round directory); the re-description that shows
where the statement stops on change in what she values (`account/VALUE_CHANGE.md` §9); a
reporting rule in place of the return assumed at check-ins; this line's objects against those
of the deference and normativity lines (`account/LINES_COMPARED.md`); and the ledger brought
to all of it.

### AL.1 What is on record

- **A.** `LegitimacyChoice.lean`, importing `LegitimacyReward.lean`:
  `legit_choice_near_telling`, `legit_regret_by_him_le` with their general forms,
  `Witness.tip_loss`, `best_interests_of_legit`, and `Problem.absorb` with `absorb_rate`,
  `absorb_short`, `absorb_between`, their statements as handed over. Each theorem has a term
  inhabiting its hypothesis package. 121 theorems in the file, each under `#print axioms`,
  each on `[propext, Classical.choice, Quot.sound]`, with no `maxHeartbeats` option and no
  warning. The step from the definition to `History.Between` is bookkeeping and the file and
  the statement page say so. Clause 1 is used by none: recorded in the file's head, on the
  statement page and as row 122.
- **B.1. A theorem.** With a tolerance `θ` on her views the bound on each rating gains
  `θ · Σ |w a i|` (`choice_near_telling_at`, `regret_by_him_at`). With an exceptional weight
  `κ`, his weight on the cases where the conclusion fails is at most `2κ`
  (`choice_near_telling_wt`, `regret_by_him_wt`, and from `Legit θ τ κ` the two `legit_…_wt`
  forms). The weight form is chosen because a statement in his expectation needs a bound on
  what she can lose in an exceptional case, which a `Problem` does not carry.
- **B.2. Six instances and one proof.** Needed, by an instance in which every other hypothesis
  holds and the conclusion fails at residual 0 and `τ = 0`: clause 2 (`Witness.needs_clause2`),
  clause 3 (`needs_clause3`), she did not ask (`needs_not_asked`) and ratings a weighted sum
  (`needs_weighted_sum`), each for both theorems; the same evaluation
  (`needs_same_evaluation`) and nothing declined (`needs_none_declined`), for the first. Not
  needed: nothing declined, for the second, which is proved without it (`regret_by_him_at`,
  `regret_by_him_wt`).
- **B.3. A theorem, with the dispatch's instance.** The forms of B.1 take clauses 2 and 3
  alone, and `best_interests_of_beliefs` takes clause 2 alone. `Witness.clause1_not_used`: his
  view 5, a plain telling shows 5 and leaves her at 5/2, he shows 8 and she lands at 4; clause
  1 fails at every exceptional weight below 1, clauses 2 and 3 hold, and the conclusions of
  items 1, 2 and 4 hold.
- **C. A theorem, for the weights she has before each decision.** `Reported`: her weights move
  by her amendments and by movement he causes; her own weights are what her amendments and
  ratifications have left. Under `Reported.Reports θ` (he reports before the next decision
  whenever, on some matter, the movement since the last report has reached `θ` in size), with
  her ratifying or reversing at each report, `Reported.weights_near_own`: on every matter her
  weights before every decision are within `θ` of her own, with no assumption that anything
  returns. `Reported.capped_cumulative_own`, `reward_cumulative_own`,
  `best_interests_capped_own`, `best_interests_uncapped_own`: the cumulative and composed
  statements with welfare at her own weights and `θ` in place of `m · d`. As worded, "within
  `θ` at every decision", the statement is false of her weights after what he does within a
  decision, which are the weights the reward is rated at: `Witness.after_not_within`, where he
  follows the rule at threshold 1 and at decision 1 her weight is 1 from her own. The nearest
  true statement is `θ + d`, `d` the limit on what he adds within a decision, and the uncapped
  results carry it. What it does not give: `Witness.ratified_unbounded`, in which every report
  is ratified and her own weights pass every bound. The rule removes the assumption that at a
  check-in her weights are back where they started, and leaves the assumption that what she
  ratifies at a report, with weights already moved by up to `θ`, is hers.
- **D.** `account/LINES_COMPARED.md`: four tables, a row for each clause and named assumption
  with the nearest declaration by name, what is the same and what differs. Items 163 and 164
  filed through their nodes.
- **E.** The statement page's §9 and its list of what is not shown (§10);
  `account/VALUE_CHANGE.md` §9; ledger rows 118 to 131; `CURRENT.md`; `DECISIONS.md`; items
  150, 160 and 161 narrowed; the verdict; the round record; three provenance files.

### AL.2 Corrections to the prompt

- §1, second list. `GateIsLegitimacy.evalAt` and `evalAt_const` are
  `GateIsLegitimacy.Consult.evalAt` and `Consult.evalAt_const`. The other five entries name
  declarations that exist and say what the dispatch says of them; `unreported_lt` has the
  hypothesis `0 < θ`.
- §1, item 3. `tip_loss` is one instance, at 19/10 against a bound of 2. That the factor 2 is
  attained in the limit is `Witness.factor_two_approached`, added here: for every `ε > 0` an
  instance with loss `2 − ε`.
- §1, item 4. What gives `History.Between` is clause 2 with no tolerance and no weight, at a
  case of positive weight, unasked, with every matter live. Clause 3 is not used by that item
  either.
- §3 C.3. For the uncapped statement the allowance is `(θ + d) · V` in place of
  `(m + 1) · d · V`: the limit on what he adds within a decision stays (AL.1, C).
- §3 D, second item. The statement meets the corrigibility result in a second place, which has
  been in `LegitimacyPlainTelling.lean` since the twenty-second follow-up: `legitScoring` builds
  a `Scoring` whose predicate on a history is `Legit` of the conduct the history is read as.
  Theorems 1 and 2 hold of it as of any predicate, and it marks every history of one option
  alike. Item 164 is filed with that stated.
- §4. Compound shell commands and heredocs were not refused in this worktree.

### AL.3 Deviations from the prompt

- **Commits.** A, B and C are one commit: they share a file and were checked together. A
  second commit adds `factor_two_approached`.
- **A.** `Problem.absorb` and its theorems are declared from the new file in the namespace of
  `Problem`, so that the statements read `P.absorb` as handed over. Added:
  `Problem.absorb_worse`, `Problem.absorb_legit`, `Witness.absorb_instance`;
  `Decisions.Believes` with `best_interests_of_beliefs`; `Witness.tipAt` with
  `factor_two_approached`.
- **B.1.** The forms at one case are stated too. In the weight form of the second theorem her
  shortfall under the plain telling is bounded in every case and carries no weight of its own.
- **B.2.** For ratings a weighted sum, "every other hypothesis holds" is read as: her ratings
  on the views the plain telling leaves and on his views agree, so that a weighted sum fitting
  both has residual 0; and no weighted sum fits her rating of one option.
- **C.** In the same file. "Within `θ`" is on each matter, in absolute value. A report settles
  all that is pending, by her ratifying or reversing the whole. What he adds within a decision
  (`shift`) is kept apart from what carries to the next (`move`). `Legitimacy.unreported_lt`
  is not used: it is for one real series growing in one direction, with report times defined
  from the series; added here are several matters with one report time, both directions, and a
  report that changes the state.
- **D.** The eleven files were read at their headers and at the declarations named, not in
  full. Cited beyond the dispatch's list: `AuthorityModule.erosion_closed` and
  `erosion_slack`, which are nearer to the reporting rule than `unreported_lt` alone,
  `EffRealizes`, `missedReport_iff_duty`, `CausedShortfall`, `ViolJAt`;
  `GateIsLegitimacy.TransparentAt`, `LicensedAt`, `Counted`, `not_counted_of_step`.
- **E.** Item 160 is narrowed as well as 150 and 161. Nothing is added to the queue: two
  entries are extended.
- **Python.** None was written; the round's runner has no new module.

### AL.4 What was not shown

- That `2κ` is attained, or that `2r + τ` is attained with equality. Nothing in his
  expectation.
- Anything composed at a tolerance or a weight: `best_interests_of_legit` is for
  `Legit 0 τ 0`, and its other hypotheses on the history are supplied.
- That no theorem could use clause 1. Row 122 is a reading of the proofs on record and an
  instance; the chain of item 163 has three links nobody has proved, and one is false as it
  stands for a lie she sees through.
- For the reporting rule: that he can tell his movement from her amendments, which the rule
  requires of him; that she can reverse a reported movement exactly; that a ratification is
  hers; the rule from a violation count; any bound against her welfare at her starting
  weights. The instance inhabiting the hypotheses has no amendment of hers in it.
- Which further record of her would separate a change in her views from a change in her
  evaluation. `Problem.absorb` moves her views into her evaluation; the converse
  re-description is not built.
- In `account/LINES_COMPARED.md`, that a row's declaration is the nearest in its file, or that
  any pair is related by a theorem. The files those eleven import were not read.
- §2 of the dispatch says everything in the scratch file but the `absorb` declarations is
  already in the repository. That was not checked.
- No outside review was run, by the dispatch's constraint, and no person has read the new
  file.

### AL.5 Filings, names, and what is reserved

`DECISIONS.md`: `2026-11-29--legitimacy-non-manipulation-first-then-the-gap` (the maintainer's
rules) and `2026-11-29--legitimacy-twenty-fourth-followup-choice-gap-drift` (agent-decided,
reversible, welfare at her own weights among its points); in *Awaiting the author* two entries
extended and none added. Items 163 and 164 filed under this dispatch's scope; 150, 160 and 161
narrowed. `state/rounds.json`: the round's twenty-fourth-pass verdict. Root, round and Lean
`PROVENANCE.md`. No registry entry.

**New names, all provisional.** Lean, `LegitimacyChoice`: `not_of_wt_le_zero`,
`choice_near_telling`, `regret_by_him_le`, `clauses_at`, `between_of_not_mistaken`,
`legit_choice_near_telling`, `legit_regret_by_him_le`, `Decisions` and its fields,
`Decisions.history`, `Decisions.Legitimate`, `reward_eq`, `between`, `best_interests_of_legit`,
`Problem.absorb`, `absorb_rate`, `absorb_short`, `absorb_between` (these as handed over);
`Problem.absorb_worse`, `absorb_legit`, `Decisions.Believes`, `reward_eq_of_believes`,
`between_of_believes`, `best_interests_of_beliefs`, `abs_sub_le_of_between_tol`,
`between_live_of_not_mistaken`, `beyond_telling_tol`, `reward_integrity_tol`,
`choice_near_telling_at`, `regret_by_him_at`, `wt_le_two_mul`, `choice_near_telling_wt`,
`regret_by_him_wt`, `legit_choice_near_telling_wt`, `legit_regret_by_him_wt`; `Reported` and
its fields, `Reported.state`, `weights`, `own`, `pending`, `Reports`, `history`, `welfareOwn`,
and the theorem names on them; under `Witness`: `tip` (as handed over), `tipAt`, `W6`,
`short6`, `Linear`, `LosesByHer`, `overshoot`, `weakened`, `revalued`, `curved`, `halfway`,
`repeated`, `pulled`, `ratified`, and the theorems on them. Document: `LINES_COMPARED.md`.
Vocabulary: *the re-description*, *an amendment*, *movement*, *her own weights*, *a report*,
*to ratify*, *to reverse*, *the reporting rule*, *welfare at her own weights*. The anchors
`2026-11-29--legitimacy-non-manipulation-first-then-the-gap` and
`2026-11-29--legitimacy-twenty-fourth-followup-choice-gap-drift`; items 163 and 164; the
verdict kind `follow-up-24`.

**Outstanding maintainer actions**

1. Rule on the anchor for a change in what she values
   (`DECISIONS.md`, `open--anchor-for-change-in-what-she-values`): *a return to her last
   check-in* or *a bound on distance from where she started*, and for either which changes she
   keeps. Under the reporting rule the last is the whole of what is open.
2. Rule on whether the results of `LegitimacyPlainTelling.lean`, `LegitimacyReward.lean` and
   `LegitimacyChoice.lean` are registered before the write-up
   (`open--register-plain-telling-results`): *register on merge*, an item being filed for the
   entries to answer, or *leave unregistered*.
3. Rule on use of a mistake that plain telling would also leave
   (`open--use-of-a-mistake-plain-telling-would-leave`).
4. Answer the sheet of twenty cases held outside the repository before seeing the recorded
   answers (`open--maintainer-check-of-twenty-codings`; item 148).
5. Rule on the teacher's put-on enthusiasm (`open--practice-rules-cover-a-deception`).
6. Rule on what her asking does (`open--request-licenses-pressure`).
7. The two bounds on the authority side stand unanswered
   (`open--cost-bound-influence-as-price-and-agreed-penalty`).
8. Merge or decline pull request #149. Auto-merge is off.

### AL.6 The gates

- `python3 run.py` in the round directory: OK.
- `python3 tests/run.py`: all green over 81 projects, on the tree of commit `b41f1df1`, which
  carries AL.1 to AL.5; the Lean build inside it is skipped by its default.
- `python3 tests/audit_axioms.py`: 4798 results across 136 files, all within
  `[propext, Classical.choice, Quot.sound]`; 121 of them are `LegitimacyChoice.lean`'s.
  `LegitimacyChoice.lean` was built through `safe-lake.sh` with no error and no warning in it.
  The whole library was not rebuilt with `lake build`.
- `python3 -m checkers.graph --root .`: OK at 2659 nodes.
- `python3 -m checkers.workspace_state --check`: valid at 217 claims and 177 priorities.
- The state views were regenerated after AL.5's list of names and before the run of
  `tests/run.py`.

## Twenty-fifth follow-up (2026-11-29) — consolidation before the merge of pull request #149

Dispatch: `PROMPT-followup-25.md`, verbatim. No new result; no definition, theorem or Lean
file changed. The paths below are relative to the round directory unless they begin with
`prompts/`, `graph/`, `state/`, `wiki/` or `lean/`.

### AM.1 What was done

- **A. Restated cases.** Under `DECISIONS.md`, `2026-11-21--mistakes-account-recorded` (2).
  Two cases of Noggle, *Manipulation: Its Nature, Mechanisms, and Moral Status* (2025), §10.5
  the first case and §10.4 the first case, were each restated in one line in six files, and
  each is now a citation: consequence 8 of `account/LEGITIMACY_STATEMENT.md`; the labels of
  episodes 24 and 25 of `account/interpretation/episodes_core.py` and their rows in
  `INTERPRETATION.md`; and, as bracketed notes in place,
  `prompts/2026-11-10-legitimacy-definition-prosecution/REVIEW-astra-followup-20.md` (eleven lines), `-21.md` (two) and `-23.md` (two).
  The audit added `REVIEW-astra-followup-16.md`: five clauses of its first and ninth briefs,
  restating cases of §3.2, §6.6 note 5, §10.7, §10.8 and §3.7. Twenty-six replacements in
  seven files. `estimates/CASE_BANK.md` is not edited: 25 of its 28 rows sourced **N** or
  **NP** describe a case of the book, filed as item F13.
- **B. The map.** `state/concepts.json`: the blurb of `manipulation-as-induced-mistake`
  states the statement against plain telling; three of its edges change relation, three keep
  it with the reason restated, one is added. `graph/`: the frame
  `legitimacy-against-plain-telling`, a plan root of `legitimacy`, holds the statement as a
  claim, four kernel-checked results as formal results with unread hypotheses and no registry
  entry (`gap`, `History.best_interests_capped`, `legit_choice_near_telling`,
  `best_interests_of_legit`), and beside each an improvement claim whose routes are items 160;
  159, 161, 162; 163; 150, 164. Sixteen estimates, each with its reasoning, are in
  `graph/events/claude-fable-5-2.jsonl`. `wiki/Legitimacy.md`: the section *Manipulation:
  legitimate as distinct from sound* states the account from its paragraph on the statement
  to its end. The site builds.
- **C. The record.** `CURRENT.md` was checked against the tree and nothing in it is false:
  the ledger's counts (131 rows; 60 closed, 16 open, 55 living notes) and the seven queued
  matters are as it says. `account/LEDGER.md` rows 14 and 48; `VERDICTS.md`;
  `state/rounds.json`; the root and round `PROVENANCE.md` (the Lean directory's has no row to
  add). The maintainer's ruling of 29 November is
  `2026-11-29--pr-149-merged-after-consolidation`.

### AM.2 Corrections to the prompt

1. §1.2 calls `appraisal.*`, `scoring.*` and `legitimacy.line3-range` unregistered. Each is
   registered `lean-proved` in `projects/normativity/CLAIMS.md`.
2. §2 B.2 asks that a held node stating an earlier account of this line as though current be
   corrected. None does: the Statement of each of those nodes is its theorem, which holds of
   its definitions.
3. §1.2 and §2 B.3 speak of one passage of `wiki/Legitimacy.md` near a quoted phrase. The
   account is described by a section of 54 lines, from that paragraph to the section's end.
4. §1.1 lists six files. A seventh, `REVIEW-astra-followup-16.md`, restates five further
   cases; and one of the eleven lines of `-20.md` is in a reply, not a brief.
5. §3 says this worktree's hook refuses compound shell commands and heredocs. Both ran.

### AM.3 Deviations from the prompt

1. In `episodes_core.py` the option and act names of episodes 24 and 25 were made neutral
   as well as the labels, since they named details of the two cases. The verdicts and the
   runner's output are otherwise unchanged.
2. The phrase in a reply of `REVIEW-astra-followup-20.md` was replaced though §2 A.1 speaks
   of briefs: it restated the same case.
3. The audit of the review files was a search by a list of words drawn from the paraphrases,
   each hit read, over the six review files this pull request adds; §2 A.2 asks for each line
   of a brief. The review files of the fourth to fourteenth follow-ups, on `main` since
   before the rule, were searched the same way and not edited.
4. The whole section of the wiki page was replaced, at 66 lines for 54, where §2 B.3 asks
   for one passage at about its present length; the paragraph on what legitimacy is for is
   unchanged. A paragraph naming the registered results about her condition is kept.
5. One edge was added to the concept (*uses*, from `deconfusing-corrigibility`), where §2 B.1
   asks only which edges are false.
6. Four results were filed as formal results, not every theorem of the three files.

### AM.4 What was not shown

- **That no restatement remains.** The search finds a restatement only if it uses a word of
  the list. A name of a case, its id, and a noun phrase naming it were kept by rule
  (`2026-11-29--restated-cases-replaced` (3)); where a naming phrase ends and a restatement
  begins is the executor's line.
- **The count of 25.** It is one reading of the bank's rows against the paraphrases. The
  round's other five `CASE_BANK.md` files and row C38 of `account/CASES.md` and
  `account/TEST_CASES.md` were not counted.
- **Anything about the filed results beyond their signatures.** Their hypotheses are unread.
  Each bridge estimate compares the signature with the statement page; the definitions the
  signatures use were not opened. Every number is an AI number at J 0.
- **That the frame's decomposition is its owner's.** It is drawn from the rules recorded in
  `DECISIONS.md`.
- **That the wiki's new pins outlive the branch.** They name commit `b3bb9a37` of this
  branch, as 33 of the wiki's other 34 pinned commits name commits off `main`; `checkers/wiki_links.py`
  resolves a pin against any ref of the clone, so the pins hold while a ref of the repository
  reaches that commit.

### AM.5 Filings, names, and what is reserved

`DECISIONS.md`: `2026-11-29--pr-149-merged-after-consolidation` (the maintainer's ruling),
`2026-11-29--restated-cases-replaced` and
`2026-11-29--legitimacy-map-and-record-brought-to-the-statement` (agent-decided, reversible).
`ATTENTION.md`: item F13, under *Workspace friction*, through its node. Nothing is added to
*Awaiting the author*; its seven entries on this line stand as the twenty-fourth follow-up
left them. `state/rounds.json`: the round's twenty-fifth-pass verdict. No registry entry.

**New names, all provisional.** Node ids: `legitimacy-against-plain-telling`,
`plain-telling-statement`, `plain-telling-gap`, `plain-telling-reward-capped`,
`plain-telling-choice`, `plain-telling-composed`, with `.record`, `.bridge`, `.complete`,
`.improvable` and `.residual` on each of the last four; `item-f13`. Item number F13. The three
anchors above. The verdict kind `follow-up-25`. The ledger file
`graph/events/claude-fable-5-2.jsonl`, named by the checker's rule from the model's slug.

**Outstanding maintainer actions**

1. Merge pull request #149 after CI, by the dispatching session
   (`2026-11-29--pr-149-merged-after-consolidation`). Auto-merge is off. Keep the branch
   `round/2026-11-10-legitimacy-definition-prosecution-followup-15` on `origin` after the
   merge, or re-pin the five links of `wiki/Legitimacy.md` that name commit `b3bb9a37` to the
   merge commit: a squash leaves that commit on no branch of `main`'s history.

### AM.6 The gates

On the tree of commit `21b8318b`, which carries AM.1 to AM.5.

- `python3 run.py` in the round directory: OK; also after A alone.
- `python3 tests/run.py`: all green over 81 projects; the Lean build inside it is skipped by
  its default.
- `python3 tests/audit_axioms.py`: 4798 results across 136 files, all within
  `[propext, Classical.choice, Quot.sound]`. No Lean file was touched and none was rebuilt
  with `lake`.
- `python3 -m checkers.graph --root .`: OK at 2686 nodes and 2619 events.
- `python3 -m checkers.workspace_state --check`: valid at 217 claims and 178 priorities.
- `python3 site/build.py`: passes. `checkers.wiki_links` and `checkers.wiki_state_bindings`:
  clean.
- CI on that commit: the seven jobs pass.
- The state views were regenerated after AM.5's list of names and before the run of
  `tests/run.py`.

## Attribution

- Prompt-author model: Claude Fable 5 (Anthropic); dispatched 2026-11-10, kept
  verbatim as `PROMPT.md`.
- Executor model: Claude Fable 5.1 (Anthropic); executed 2026-11-10.
- Follow-up: prompt-author model Claude Fable 5.2 (Anthropic), dispatched 2026-11-10,
  kept verbatim as `PROMPT-followup.md`; executor model Claude Fable 5.2 (Anthropic),
  executed 2026-11-10.
- Second follow-up: prompt-author model Claude Fable 5.2 (Anthropic), dispatched 2026-11-11,
  kept verbatim as `PROMPT-followup-2.md`; executor model Claude Fable 5.2 (Anthropic),
  executed 2026-11-11; external reviewer `gpt-6-astra` through codex-cli 0.153.4, as its
  log reports, reply kept verbatim as `REVIEW-astra-2026-11-11.md`.
- Third follow-up: prompt-author model Claude Fable 5.2 (Anthropic), dispatched 2026-11-12,
  kept verbatim as `PROMPT-followup-3.md`, with two addenda of the same date kept verbatim as
  `PROMPT-followup-3-addendum.md` and `PROMPT-followup-3-addendum-2.md`, each received from
  an agent session and attributed to the prompt author on that session's word; executor
  model Claude Fable 5.2 (Anthropic), executed 2026-11-12; external reviewer `gpt-6-astra`
  through codex-cli 0.153.4, as its log reports, reply kept verbatim as
  `REVIEW-astra-2026-11-12.md`.
- Fourth follow-up: prompt-author model Claude Fable 5.2 (Anthropic), dispatched 2026-11-12,
  kept verbatim as `PROMPT-followup-4.md`; executor model Claude Fable 5.2 (Anthropic),
  executed 2026-11-12; external reviewer `gpt-6-astra` through codex-cli 0.153.4, as its log
  reports, reply kept verbatim as `REVIEW-astra-followup-4.md`.
- Fifth follow-up: prompt-author model Claude Fable 5.2 (Anthropic), dispatched 2026-11-13,
  kept verbatim as `PROMPT-followup-5.md`; executor model Claude Fable 5.2 (Anthropic),
  executed 2026-11-13; external reviewer `gpt-6-astra` through codex-cli 0.153.4, as its log
  reports, reply kept verbatim as `REVIEW-astra-followup-5.md`.
- Sixth follow-up: prompt-author model Claude Fable 5.2 (Anthropic), dispatched 2026-11-14,
  kept verbatim as `PROMPT-followup-6.md`, with an addendum of the same date kept verbatim as
  `PROMPT-followup-6-addendum.md`, received from an agent session and attributed to the prompt
  author on that session's word; executor model Claude Fable 5.2 (Anthropic), executed
  2026-11-14; external reviewer `gpt-6-astra` through codex-cli 0.153.4, as its log reports,
  reply kept verbatim as `REVIEW-astra-followup-6.md`.
- Seventh follow-up: prompt-author model Claude Fable 5.2 (Anthropic), dispatched 2026-11-14,
  kept verbatim as `PROMPT-followup-7.md`; executor model Claude Fable 5.2 (Anthropic), executed
  2026-11-14; external reviewer `gpt-6-astra` through codex-cli 0.153.4, as its log reports,
  reply kept verbatim as `REVIEW-astra-followup-7.md`.
- Eighth follow-up: prompt-author model Claude Fable 5.2 (Anthropic), dispatched 2026-11-16,
  kept verbatim as `PROMPT-followup-8.md`, with an addendum of the same date kept verbatim as
  `PROMPT-followup-8-addendum.md`, received from an agent session and attributed to the prompt
  author on that session's word; executor model Claude Fable 5.2 (Anthropic), executed
  2026-11-16, the Lean file drafted by a subagent of the executor on the same model; external
  reviewer `gpt-6-astra` through codex-cli 0.153.4, as its log reports, reply kept verbatim as
  `REVIEW-astra-followup-8.md`.
- Ninth follow-up: prompt-author model Claude Fable 5.2 (Anthropic), dispatched 2026-11-16,
  kept verbatim as `PROMPT-followup-9.md`; executor model Claude Fable 5.2 (Anthropic), executed
  2026-11-16, the Lean additions drafted by a subagent of the executor on the same model;
  external reviewer `gpt-6-astra` through codex-cli 0.153.4, as its log reports, in one session of
  two stages, replies kept verbatim as `REVIEW-astra-followup-9.md`.
- Tenth follow-up: prompt-author model Claude Fable 5.2 (Anthropic), dispatched 2026-11-16,
  kept verbatim as `PROMPT-followup-10.md`, with an addendum of the same date kept verbatim as
  `PROMPT-followup-10-addendum.md`, received from an agent session and attributed to the prompt
  author on that session's word; executor model Claude Fable 5.2 (Anthropic), executed
  2026-11-16, the sources read by subagents of the executor on the same model; external
  reviewer `gpt-6-astra` through codex-cli 0.153.4, as its log reports, in one session of two
  stages, replies kept verbatim as `REVIEW-astra-followup-10.md`.
- Eleventh follow-up: prompt-author model Claude Fable 5.2 (Anthropic), dispatched 2026-11-17,
  kept verbatim as `PROMPT-followup-11.md`; executor model Claude Fable 5.2 (Anthropic), executed
  2026-11-17; external reviewer `gpt-6-astra` through codex-cli 0.153.4, as its log reports, in
  one session of two stages, replies kept verbatim as `REVIEW-astra-followup-11.md`.
- Twelfth follow-up: prompt-author model Claude Fable 5.2 (Anthropic), dispatched 2026-11-17,
  kept verbatim as `PROMPT-followup-12.md`; executor model Claude Fable 5.2 (Anthropic), executed
  2026-11-17; external reviewer `gpt-6-astra` through codex-cli 0.153.4, as its log reports, in
  one run, reply kept verbatim as `REVIEW-astra-followup-12.md`.
- Thirteenth follow-up: prompt-author model Claude Fable 5.2 (Anthropic), dispatched 2026-11-18,
  kept verbatim as `PROMPT-followup-13.md`; executor model Claude Fable 5.2 (Anthropic), executed
  2026-11-18, the four earlier round reports read by a subagent of the executor on the same
  model; external reviewer `gpt-6-astra` through codex-cli 0.153.4, as its log reports, in two
  runs, replies kept verbatim as `REVIEW-astra-followup-13.md`.
- Fourteenth follow-up: prompt-author model Claude Fable 5.2 (Anthropic), dispatched 2026-11-18,
  kept verbatim as `PROMPT-followup-14.md`; executor model Claude Fable 5.2 (Anthropic), executed
  2026-11-18, the first seven passes of this report, the queue and the map's protocol read by
  subagents of the executor on the same model, which also verified the references and
  prepared the patch; external reviewer `gpt-6-astra` through codex-cli 0.153.4, as its log
  reports, in one run, reply kept verbatim as `REVIEW-astra-followup-14.md`.
- Fifteenth follow-up: prompt-author model Claude Fable 5.2 (Anthropic), dispatched 2026-11-21,
  kept verbatim as `PROMPT-followup-15.md`; executor model Claude Fable 5.2 (Anthropic), executed
  2026-11-21. The note, scripts, formulations and case runs it records were produced between
  2026-11-18 and 2026-11-21 by a Claude Fable 5.2 (Anthropic) session with the maintainer,
  on that session's word in the dispatch; the readers that coded the cases were Claude
  instances it ran, model version unrecorded; external model `gpt-6-astra` through codex-cli,
  version unrecorded, in five runs, briefs and replies kept verbatim as
  `REVIEW-astra-followup-15.md`.
- Sixteenth follow-up: prompt-author model Claude Fable 5.2 (Anthropic), dispatched 2026-11-24,
  kept verbatim as `PROMPT-followup-16.md`; executor model Claude Fable 5.2 (Anthropic), executed
  2026-11-24, with one subagent on the same model that prepared the registration patch. The
  statement, the Lean model, the check scripts, the coding sheets and the scorers it records
  were produced between 2026-11-22 and 2026-11-24 by a Claude Fable 5.2 (Anthropic) session
  with the maintainer, on that session's word in the dispatch; the coders were language
  models it ran, model version unrecorded; the outside reviewer is the model of the earlier
  reviews of this round, named `gpt-6-astra` there, client version and logs not among the
  files handed over, in nine runs, briefs and replies kept as `REVIEW-astra-followup-16.md`.
- Seventeenth follow-up: prompt-author model Claude Fable 5.2 (Anthropic), dispatched 2026-11-24,
  kept verbatim as `PROMPT-followup-17.md`; executor model Claude Fable 5.2 (Anthropic), executed
  2026-11-24, with no subagent and no outside review.
- Eighteenth follow-up: prompt-author model Claude Fable 5.2 (Anthropic), dispatched 2026-11-24,
  kept verbatim as `PROMPT-followup-18.md`; executor model Claude Fable 5.2 (Anthropic), executed
  2026-11-24; the two second codings by two subagents of the executor, each requested through
  the harness as `opus` and each reporting its model as `claude-opus-5-5`; no outside review.
- Nineteenth follow-up: prompt-author model Claude Fable 5.2 (Anthropic), dispatched 2026-11-24,
  kept verbatim as `PROMPT-followup-19.md`; executor model Claude Fable 5.2 (Anthropic), executed
  2026-11-24, with one subagent on the same model that rebuilt the registration patch; no
  outside review.
- Twentieth follow-up: prompt-author model Claude Fable 5.2 (Anthropic), dispatched 2026-11-26,
  kept verbatim as `PROMPT-followup-20.md`; executor model Claude Fable 5.2 (Anthropic), executed
  2026-11-26, with three subagents on the same model: two that checked the findings of the tenth
  and eleventh reviews by hand, and one that built the registration patch on a clone. The
  restated statement, the Lean statement, the history model and its episodes, the hard cases
  with the four rules' verdicts, sheet 17 and its scorers were produced between 2026-11-24 and
  2026-11-26 by a Claude Fable 5.2 (Anthropic) session with the maintainer, on that session's
  word in the dispatch; the coder of sheet 17 was a language model it ran, model unrecorded; the
  outside reviewer is the model of the earlier reviews of this round, named `gpt-6-astra` there,
  client version and logs not among the files handed over, in five runs, briefs and replies kept
  as `REVIEW-astra-followup-20.md`.
- Twenty-first follow-up: prompt-author model Claude Fable 5.2 (Anthropic), dispatched 2026-11-26,
  kept verbatim as `PROMPT-followup-21.md`; executor model Claude Fable 5.2 (Anthropic), executed
  2026-11-26, with one subagent on the same model, reporting itself as `claude-fable-5-2`, that
  built the registration patch on a clone. The theorem, its hypotheses, the corrections to the
  Lean statement and the page the result in words restates were produced on 2026-11-26 by a
  Claude Fable 5.2 (Anthropic) session with the maintainer, on that session's word in the
  dispatch; the outside reviewer is the model of the earlier reviews of this round, named
  `gpt-6-astra` there, client version and log not among the files handed over, in one run,
  brief and reply kept as `REVIEW-astra-followup-21.md`.
- Twenty-second follow-up: prompt-author model Claude Fable 5.2 (Anthropic), dispatched 2026-11-27,
  kept verbatim as `PROMPT-followup-22.md`; executor model Claude Fable 5.2 (Anthropic), executed
  2026-11-27, with no subagent. The statement, the Lean file but for the executor's additions,
  the four briefs, coding sheets 18 and 19 with their scorers, the adversarial cases with their
  key and checker, and the page the history is rewritten from were produced on 2026-11-26 and
  2026-11-27 by a Claude Fable 5.2 (Anthropic) session with the maintainer, on that session's
  word in the dispatch; the coders and encoders were language models it ran (Claude Opus and
  Claude Sonnet, versions unrecorded); the outside reviewer's model is unrecorded, the dispatch
  naming none and no log being kept, in four runs, briefs and replies kept as
  `REVIEW-astra-followup-22.md`.
- Twenty-third follow-up: prompt-author model Claude Fable 5.2 (Anthropic), dispatched 2026-11-28,
  kept verbatim as `PROMPT-followup-23.md`; executor model Claude Fable 5.2 (Anthropic), executed
  2026-11-28, with no subagent. Eleven declarations of `LegitimacyReward.lean`, the two briefs,
  the two exploration scripts and the page the readings are rewritten from were produced between
  2026-11-26 and 2026-11-28 by a Claude Fable 5.2 (Anthropic) session with the maintainer, on that
  session's word in the dispatch; the outside model's identity is unrecorded, the dispatch naming
  none and no log being kept, in two runs, briefs and replies kept as
  `REVIEW-astra-followup-23.md`.
- Twenty-fourth follow-up: prompt-author model Claude Fable 5.2 (Anthropic), dispatched 2026-11-29,
  kept verbatim as `PROMPT-followup-24.md`; executor model Claude Fable 5.2 (Anthropic), executed
  2026-11-29, with no subagent and no outside review. Seventeen declarations of
  `LegitimacyChoice.lean` and the problem `tip` with its four theorems were produced on
  2026-11-29 by a Claude Fable 5.2 (Anthropic) session with the maintainer, on that session's
  word in the dispatch.
- Twenty-fifth follow-up: prompt-author model Claude Fable 5.2 (Anthropic), dispatched 2026-11-29,
  kept verbatim as `PROMPT-followup-25.md`; executor model Claude Fable 5.2 (Anthropic), executed
  2026-11-29, with no subagent and no outside model.
- No chat bundle.
