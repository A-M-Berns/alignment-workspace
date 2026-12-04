# REPORT — A cap on a listed irreversible event

Round directory: `projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event/`
(below, *the round directory*). Runner: `python3 run.py` there. Lean:
`lean/Workspace/Deference/Contrib/ExposureGate.lean` (`EG`). Round record: `state/rounds.json`,
id `2026-12-04-cap-on-listed-event`. Pull request: #154; the merge is the maintainer's.

| | |
|---|---|
| prompt author | Claude Fable 5.2 (Anthropic), in a session with the maintainer; `PROMPT.md` verbatim |
| executor | Claude Fable 5.2 (Anthropic) |
| date | 2026-12-04 |

**Verdict: CAP-STANDS-ON-THE-EXECUTED-RECORD.** The cap is recorded with the corrections of
review 49. Its finite form is kernel-checked and registered; the unbounded horizon and the
countable class are on paper. Compliance with the gate and the grain of truth are assumed, and
nothing shows that a useful adviser passes the gate.

## 1. What was delivered

**A.** `STATEMENT.md`: brief 49 with the seven corrections the dispatch lists. Section 1 is a
class of processes under a common protocol and the one-step condition, with the two information
sets named. The cap is stated for any admissible charge; the positive-part charge is adopted
and the signed charge and the lottery charge are described. Claim 2 is given the full
information before the next act, and the record alone by averaging. Claim 3 has the audit's
timeline and (iii) as the law of `p_{k+H+1}`. Section 2.5 is the finite form with the proof by
one potential, and 2.6 the hypotheses of item 180, each with an instance. Beside it:
`README.md`, `CURRENT.md`, `REVIEWS.md` (two rows and a table for review 49), `PROVENANCE.md`.

**B.** One Lean file, 98 declarations, each under `#print axioms`: 97 print
`[propext, Classical.choice, Quot.sound]` and `Rec`, an abbreviation, prints no axioms. No
existing Lean file is edited.

- *Setting.* `World O A M` (kernels, prior, reference policy, event, horizon) and
  `Protocol O A B`: at an executed record and a bookkeeping state of a finite type `B`, a
  distribution over (executed act, next bookkeeping state). The protocol does not mention the
  model, and the observation is drawn from the kernel at the executed act, so the common
  protocol and the one-step condition hold by construction.
- *Exposure.* `World.expo`, `psi`, `drift`; `expo_of_E` (it is `1` on the event), `psi_step` and
  `drift_ref` (zero expected change under the reference act).
- *Credible set.* `World.Credible`: the one property, as a hypothesis-carrying structure.
  `World.initialSegment` is the shortest-initial-segment construction as an instance;
  `Credible.all` the whole class.
- *The lemma.* `World.truth_stays_from`, `truth_stays`, `pout_le_one`.
- *The cap.* `World.cap_from` (Claim 2, from every record and bookkeeping state), `cap`
  (Claim 1), `prob_le_one`; `posCharge` and `signedCharge` are two `Charge`s.
- *The audit.* `World.audit`, `audit_complies`, `audit_cap`; (iii) as `spell_law`, `arm_law`,
  `arms_agree`.
- *Inhabitant.* `Example`: two models, `Toy.once` executing the departure within the budget
  `1/5` (`complies`, `departs`), the event at `1/10` and the bound at `7/10` (`prob_eq`,
  `bound_eq`, `cap_instance`); `truth_stays_instance`, `signed`, `audit_instance`.
- *Necessity.* `Necessity.mean_charge` and `coefficient` are instances of the structures;
  `free_retries`, `learning`, `audit_raises_risk` and `unnormalised` are finite tables.
- *Registration.* `gate.listed-event-cap`, `lean-proved`, statement of record
  `Workspace.Deference.Contrib.ExposureGate.World.cap_from`, against item 180.

**The potential given with the dispatch is right as given.** `cap_from_odds` and
`pout_le_odds` are that induction, with `odds μ p = mix p/(w μ · lik μ p)` for `1/w(μ ∣ p)`. Two
points the formal proof makes explicit: the identity `1/w(μ ∣ p') = ξ(o)/(μ(o) w(μ ∣ p))` is
used over the observations with `μ(o) > 0`, the others contributing `0` on the left and a
non-negative term on the right; and the induction runs over records of positive likelihood
under `μ`, which is a hypothesis of both theorems. The minimum with `1` is not needed inside
the induction: where the truth is not credible the bound is at least `1` and the probability at
most `1`.

**C.** `run.py`: 36 checks, 0 failing, about fifteen seconds. Section A, 6 (the examples of the
statement's section 3); B, 9 (review 41); C, 11 (review 49); D, 4 (item 180's audit instance and
three hypotheses); E, 6 (the search: 1000 instances and 128576 reachable states under the
positive-part charge, 600 and 68313 under the signed charge, 600 and 106111 under the lottery
charge; the posterior-mean rule violates the cap in 4 of 3000). `tests/run.py` there hands over
to it; `VERIFICATION.md` reads each declaration and check.

**D.** Section 3 below for the record, section 4 for the map.

## 2. Deviations from the dispatch, and corrections to it

1. **One registry entry, not two.** The first push of B registered the lemma as
   `gate.truth-stays-credible` beside the cap; the entry was withdrawn in the next commit. The
   lemma is a component of the cap and no separate headline; it is kernel-checked and named in
   the cap's registry note.
2. **The audit in Lean is narrower than Claim 3.** His intended act is a function of the
   executed record; the label is not a component of the bookkeeping; and the replacement of an
   intended act that does not fit is not modelled, `audit_complies` taking as hypothesis that
   every intended act fits. With the label unstored the two arms at an intended reference act
   reach the same state, so (iii) is stated as what remains to be shown: after either arm the
   law of the record `H` decisions on is the reference policy's (`arm_law`), and at an intended
   reference act each arm gives `roll ν f (H + 1) p` (`arms_agree`). A randomised intention and
   a stored label are on paper.
3. **`Complies` is asked at every record before the horizon whose total is within the budget**,
   not only at reachable ones. A protocol can be changed at unreachable records to meet it, the
   reference act being free; the statement's compliance is on the path.
4. **The initial segment's minimality is not a declaration.** `initialSegment` is defined as
   the models whose predecessors have mass at most `β` and shown to be a `Credible`; that this
   is the shortest initial segment of mass above `β` is read from the definition.
5. **Four necessity examples are finite tables**, not instances: free retries, learning by
   trials, the audit raising her risk, unnormalised weights. Two of item 180's hypotheses
   (updating on the executed acts; the gate holding whatever was observed) have their instance
   in `run.py` only (`hyp.executed`, `hyp.instruction`). The tightness declaration is at
   `q = 1/2` and one attempt.
6. **Not in Lean, on paper:** the bound given the executed record alone; the bound with the
   expected amount spent; the lottery charge; availability sets.
7. **The dispatch's figure for the search.** It says the potential was checked on 4000 random
   instances at every reachable record by `intake/scratch/cap_checks.py`. That script checks
   the bound of Claim 2 without the minimum with `1`, with audits of `H = 0`. The runner checks
   `min{1, B}` and the lemma's potential at every reachable pair of a record and a bookkeeping
   state, with `H ∈ {0, 1}`, on 1000 instances (600 for each of the other two charges), fewer
   than the scratch's 4000 to keep the repository runner's time down.
8. **The discounted charge has no random search.** The day's scratch found one violation in
   3000 instances; a search of 600 with this runner's generator found none. The rule is shown
   to fail on the stated instance (`ex.retries`).
9. **A figure of reply 49 is corrected**: in its answer 1, after no audit at decision 0 the next
   act is `d` with probability `3/4`, not `1` (`r49.independence`, and `REVIEWS.md`).
10. **Example 4's last figure.** Under the adopted charge the full `1/2` must fit before the
    draw and is paid on execution, so a replaced attempt is free and he may retry until one
    execution: `3/8` within two decisions, `255/512` within eight, at most `1/2`. The statement
    says "one execution, retries included"; a single attempt gives `1/4`.
11. **Claim 1's proof is written for any admissible charge**, with the signed drift and a
    martingale in place of brief 49's positive part and supermartingale; review 49 passed the
    brief's proof (answer 3) and the signed form (answer 7).
12. **The runner's wiring** is the file `tests/run.py` in the round directory, which the
    repository runner discovers; `tests/run.py` at the root is not edited.
13. **The map.** The result and its improvement claim are held by the frame, not filed as
    roots (section 4).
14. **A row was added to `lean/Workspace/Deference/Contrib/PROVENANCE.md`**, which the dispatch
    does not name: the naming audit takes a Lean definition's round from it (section 3, F14).

15. **One number in the wiki is changed**, against the dispatch's "the wiki is not edited":
    `wiki/Normativity.md` line 51 binds the count of registered normativity claims to the state
    emission, and `checkers/wiki_state_bindings.py` fails once the registry has a 109th entry.
    The bound value goes from 108 to 109; no prose of the wiki is touched. The two instructions
    (register the cap; leave the wiki alone) cannot both be met with the `checkers` job green.

Paths and facts of the dispatch that were checked: the branch is cut from `main` at
`58ccfb9c`; the sections of the merged statement and its `CURRENT.md`; the four intake reviews
and two scratch files; review 45 in the merged round's `intake/reviews/`; items 173, 180 and
150; pull request #151's items 165 to 167; the Lean build outputs, which needed only the new
file built. None failed to check out.

## 3. The record of the program

- `DECISIONS.md`: `2026-12-04--cap-on-listed-event-next` (the maintainer's ruling, as rules)
  and `2026-12-04--cap-on-listed-event-recorded` (agent-decided, reversible; ten points, each
  with its rejected alternative where there is one, the choice of charge the first).
- `projects/normativity/CLAIMS.md`: the entry `gate.listed-event-cap`.
- Item nodes, rendered into `ATTENTION.md`:
  - **180**: its entry says what was delivered; `heading_notes` names the registry entry; it is
    a held task leaf, `dispatchable: false`; `item_status` stays `open`. I take it to be
    answered: each part of its deliverable has a declaration or a check, the bound in Lean in
    the finite form and on paper beyond it.
  - **173**: its entry says the listed event is answered by the cap and what stays open (a
    bound where no listed event registers the worsening; its part (c)). I take it to be open.
  - **183** to **186**, filed open, `maintainer_order` 196 to 199: a setting in which a useful
    adviser passes the gate; enforcement or audit of the gate; the cap for an unbounded horizon
    and a countable class in Lean; what the composition with the corrigibility theorems needs
    from the cap. The numbers and orders are free on `main` and on pull request #151.
  - **F14**, under *Workspace friction*, order 200: the naming audit lists the definitions of
    `EstimateDegradation.lean`, `CalibratedDegradation.lean`, `ReferenceMeasurement.lean` and
    `ChoiceSplit.lean` with the round `unrecorded`, because it reads the `PROVENANCE.md` beside
    the Lean files and those rounds recorded their files in the root one.
- Item 150 is the composition; its entry is worded against the plain-telling statement of
  November, which predates the present account. It is not edited; item 186 points at it.
- The statement of 3 December (§14) and its `CURRENT.md` (§2) each gain one paragraph pointing
  at this round's statement. Nothing else there is changed; in particular that `CURRENT.md`
  still lists item 180 under *Open*.
- `state/rounds.json`: the round record, `depends_on` the round of 3 December.
  `state/concepts.json`: the concept `cap-on-listed-event` and two links. `PROVENANCE.md`: one
  row for the round's artifacts and one attribution row. `state/views/*` regenerated.
- The wiki's prose is not edited; one state-bound count is (section 2, point 15).

Not this round's, and noticed: pull request #151's items 165 to 167 carry `maintainer_order`
181 to 183, which `main` gives to items 168 to 170. Item 173's entry cites a theorem number of
Cohen and Hutter (2020) written by an earlier round; this round did not verify it and cites the
paper by authors, year and title only.

## 4. The map

Under the frame `not-degrading-her-estimates`, held (`holds`): `gate.listed-event-cap`, a
formal result (`.record`, `.bridge`, `.complete`) with unread hypotheses, the record's Source
carrying the signature of `World.cap_from` verbatim; its improvement claim
`gate.listed-event-cap.improvable`, whose routes are items 183 to 186 and a residual; and item
180. Item 180 leaves the routes of `degradation.long-run-charge.improvable`, where item 173
stays. Held and not roots because the frame's question is about the score and the estimates it
charges, and the cap is no part of either; a held improvement claim's routes are listed and
not ranked. `enabling-work` holds F14. Six estimates in `graph/events/claude-fable-5-2.jsonl`
(046 to 051): the bridge, the residual, and the feasibility of items 183 to 186. No Statement
of an existing node changed, so no version moved. `graph/versions.json`, `graph/tasks.md` and
`graph/view.md` are the plain run's.

## 5. Component verdicts

| component | verdict | statement of record or reopening condition |
|---|---|---|
| the cap, finite form | **closed** | `Workspace.Deference.Contrib.ExposureGate.World.cap_from`, registered `gate.listed-event-cap` |
| the lemma, finite form | **open** as to registration; kernel-checked | `World.truth_stays_from`; not a statement of record |
| the cap for an unbounded horizon and a countable class | **open** | on paper, review 49; item 185 |
| Claim 3 for a randomised intention and a stored label | **open** | on paper, review 49 |
| the hypotheses of item 180 each needed | **living note** | `run.py` `hyp.*`, `item180.audit`; two finite tables |
| a useful adviser passing the gate | **open** | item 183 |
| enforcement of the gate | **open** | item 184 |
| what the composition needs | **open** | item 186, feeding item 150 |

## 6. What this round does not establish

- That any adviser of use passes the gate. The learning example bars a harmless act under
  every budget below `2`.
- Compliance. He computes exposure, the posterior, the credible set and the charges; nothing
  checks them.
- That the true dynamics of a person are a model of the class with usable prior weight. The
  last term is vacuous unless `w(μ)` is large against `1 − β`.
- Anything for an unbounded horizon or a countable class beyond the paper argument, which one
  outside review passed with corrections. The statement as rewritten after that review has
  been read by no reviewer.
- That the paper claims and the Lean are the same statement: the bridge is my reading, with an
  estimate in the ledger; the Lean has no availability sets and asks compliance off the path.
- Anything about a loss no listed event registers, the severity of the event, several events
  under one budget, or realised deterioration of her exposure.
- Anything about manipulation, or about the composition with the corrigibility theorems.
- The search is evidence for the finite theorem's instances and no proof; the Lean is the
  proof of the finite form. The checks `r41.*` restate figures of an earlier form.
- The Cohen and Hutter paper was not opened in this round: what is said to be taken from it is
  as the dispatch and review 41 describe it, and no theorem of it is cited.
- The file was put to no outside review, and no second reader checked the statement against
  the Lean.

## 7. New names (all provisional)

Lean, in `Workspace.Deference.Contrib.ExposureGate`: `Rec`, `avg_le`, `World`, `Protocol`,
`ev`, `World.ind`, `roll`, `expo`, `psi`, `drift`, `lik`, `mix`, `post`, `odds`, `Credible`,
`Credible.all`, `segment`, `heavier`, `initialSegment`, `pout`, `truth_stays_from`,
`truth_stays`, `Charge`, `spent`, `Complies`, `prob`, `cap_from_odds`, `cap_from`, `cap`,
`posCharge`, `signedCharge`, `le_posCharge`, `posCharge_le`, `audit`, `audit_step_pos`,
`audit_complies`, `audit_cap`, `spell_law`, `arm_law`, `arms_agree`; `Toy.world`, `Toy.once`
and their lemmas; `Example.q`, `world`, `cred`, `complies`, `departs`, `prob_eq`, `bound_eq`,
`cap_instance`, `truth_stays_instance`, `signed`, `audit_instance`; `Necessity.meanCharge`,
`qMean`, `meanWorld`, `mean_charge`, `oneWorld`, `coefficient`, `free_retries`, `learning`,
`audit_raises_risk`, `unnormalised`.

Vocabulary: *executed record*, *execution protocol*, *the one-step condition*, *exposure*,
*drift*, *credible set*, *admissible charge*, *positive-part charge*, *signed charge*, *lottery
charge*, *running total*, *budget*, *gate*, *complies*.

Identifiers: the registry id `gate.listed-event-cap`; the node ids it with `.record`,
`.bridge`, `.complete`, `.improvable`, `.residual`; the concept id `cap-on-listed-event`; items
183 to 186 and F14; the anchors `2026-12-04--cap-on-listed-event-next` and
`2026-12-04--cap-on-listed-event-recorded`; the verdict word
`CAP-STANDS-ON-THE-EXECUTED-RECORD`.

## 8. Gates

Run locally with Python 3.13, at `8e5cbb1f`, the commit that records deliverable D:

| gate | result |
|---|---|
| `python3 run.py` in the round directory | 36 checks, 0 failed |
| `safe-lake.sh build Workspace.Deference.Contrib.ExposureGate` | built; 97 declarations on the three axioms, 1 on none |
| `python3 tests/run.py` | ALL GREEN, 84 projects |
| `python3 tests/audit_axioms.py` | 5241 results across 141 files, all within `[propext, Classical.choice, Quot.sound]` |
| `python3 -m checkers.run` | 118 entries, `gate.listed-event-cap` among them |
| `python3 -m checkers.graph --root .` | OK, 2744 nodes, 2654 events |
| `python3 -m checkers.workspace_state --check` | valid: 223 modern claims, 139 rounds, 198 priorities |
| `python3 -m checkers.attention_render --check` | the committed file equals the render (198 items) |
| `python3 -m checkers.wiki_state_bindings`, `checkers.wiki_links` | clean |
| `python3 site/build.py` | built, 0 unresolved |

A first local run of `tests/run.py` was stopped at its forty-minute limit inside the checker
test suite, the machine being on battery and short of memory; the run recorded above is the
second, complete. CI on the pull request at `8e5cbb1f`: `dco`, `path-gate`, `conservativity`,
`consolidation-verification`, `checkers`, `lean` and `python` all pass. The commit that carries
this section changes this report only; the checks on it are on the pull request.

## 9. Outstanding maintainer actions

1. **Merge pull request #154**, or say what blocks it: `gh pr merge 154 --squash`, carrying the
   *Model attribution* section into the squashed message. Auto-merge is off.
2. **Item 180's status**: set `item_status: closed` in `graph/nodes/item-180.md` and rerun
   `python3 -m checkers.graph --root .`, or leave it open and say what is missing.
3. **The choice of charge** is agent-decided and reversible
   (`2026-12-04--cap-on-listed-event-recorded`, point 1): re-rule in `DECISIONS.md` if the
   signed charge is wanted.
