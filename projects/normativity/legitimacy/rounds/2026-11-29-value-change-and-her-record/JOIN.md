# The statement and her record: a join, tested

**A conjecture under test.** Nothing here is registered and `Problem.Legit` is as it was. The
Lean is `lean/Workspace/Deference/Contrib/LegitimacyAdmissible.lean`, namespace
`Workspace.Deference.Contrib.LegitimacyAdmissible`, importing `LegitimacyRecord.lean`;
kernel-checked, ending with `#print axioms` on each of its 37 theorems and on 22 definitions, each
auditing to `[propext, Classical.choice, Quot.sound]` or to nothing. Rerun:
`~/.claude/scripts/safe-lake.sh build Workspace.Deference.Contrib.LegitimacyAdmissible` from
`lean/` (in CI, the `lean` job); `python3 run.py` here checks every declaration named in a
table below is in the file. All names are provisional. Instances are under `Witness`.

The conjecture, the dispatching session's: a ground she cites is one of her views, and the
statement's second clause constrains her views; so *a ground is admissible when it entered at a
decision where his conduct satisfied the statement, and a change in what she values is hers
when every ground it cites is admissible and her record stays rationalizable.* It reads the
criterion of Niko Kolodny, "Preference Change for Objectivists" (draft for the NYU Colloquium
in Legal, Political and Social Philosophy, 1 October 2026), that a change pass through her
non-manipulated judgment about reasons, with "non-manipulated" as the statement and "judgment
about reasons" as her record. The reading is the dispatch's; the draft was not consulted in
this round.

## 1. A decision as both

`Decision`: a `Problem` with his conduct `c`, a plain telling `t` and a case `ω`, and a
`Reading` (`HER_RECORD.md` §3) of some of its undeclined matters as grounds, whose strengths
are her views under each of his options and his own. `Decision.caseUnder k` is the case she
would set under his option `k`: the grounds of what she does there as she views them, over the
grounds of what she passes up. `Decision.caseByHim` is the grounds of what she does under his
conduct, at his views.

Two definitions of a good ground, because the wording admits both:

- `Decision.Admissible θ τ κ i`, **the wording**: `i` is a ground of the decision and his
  conduct there satisfies `Legit θ τ κ`. It is a property of the decision; every ground of it
  is admissible or none is.
- `Decision.Sound θ i`, **the ground alone**: on `i` her view is, to within `θ`, between
  where each plain telling would leave it and his.

`Decision.sound_of_admissible`: the first gives the second where she did not ask, at a case he
gives weight. The converse fails (§3, concealment).

## 2. The first consequence

*If his conduct satisfies the statement and what she would do after a plain telling is
permitted by her record, then what she does under his conduct is permitted by her record.*

**False as worded.** The smallest case is `Witness.one_moved`. Her record: kind 0 at 3/4 over
kind 1 at 1/2. One ground of kind 0 for one option and one of kind 1 for the other. A plain
telling would leave her view of the first at 1/2; his view is 1; his conduct leaves it at 3/4.
Her view of the second is 1/2 throughout, and his. She takes the second option under both and
rates it best under both, with one evaluation. `Legit 0 0 0` holds. After the telling she
would pass up kind 0 at 1/2, which her record permits; under his conduct she passes up kind 0
at 3/4 for kind 1 at 1/2, which is her precedent reversed. One view moved, toward his.

| declaration | what it is | hypotheses | conclusion |
|---|---|---|---|
| `Witness.one_moved` | counterexample; shows the case at his views needed | his conduct satisfies `Legit 0 0 0`, unasked; same act; same evaluation; the telling overstates the case for what she does | the telling's case is permitted; hers and the case at his views are forbidden |
| `Witness.offsetting` | counterexample; shows no offsetting needed | the same, with the telling's views `(1/2, 1/2)`, his `(1, 1)`, hers `(3/4, 1/2)` | the telling's case and the case at his views are both permitted; hers is forbidden; the telling neither understates nor overstates |
| `Witness.one_kind_no_record` | counterexample | one kind of ground, an empty record, `Legit 0 0 0`, same act | the same pattern: both endpoints permitted, hers not |
| `Witness.tipped` | counterexample; shows the same act needed | `Legit 0 0 0`; her views the telling's and his; she rates her options even and his conduct tips her | the telling's case is permitted, hers forbidden |
| `Witness.past_him` | shows clause 2 needed | clause 2 fails (a view pushed past his); same act; the telling's views are his | both endpoint cases permitted; hers forbidden |
| `permitted_of_covers`, `permitted_of_stronger` | theorem | a case with winners that cover and losers that are covered; for one act, every ground for it at least as strong and every ground against at most | permission passes |
| `Decision.permitted_of_understated` | theorem | same act under his conduct and the telling; her view between on every ground; `TellingUnderstates`; the telling's case permitted | hers permitted |
| `Decision.permitted_of_overstated` | theorem | her view between on every ground; `TellingOverstates`; the case at his views permitted | hers permitted |
| `Decision.permitted_of_legit` | **the nearest true statement** | `Legit 0 τ 0`, unasked, a case he gives weight; same act; `TellingUnderstates` or `TellingOverstates`; the telling's case and the case at his views permitted | hers permitted |
| `Decision.act_eq_of_clear`, `Decision.permitted_of_legit_clear` | theorem | the last, with "same act" replaced by the setting of `legit_choice_near_telling` and her choice after the telling clear by more than `2 r + τ` | the same |
| `Witness.permitted_of_legit_instance` | inhabitant | the decision of `Witness.reached_ground_hers` | the hypotheses of `Decision.permitted_of_legit` hold together |
| `permitted_of_no_losers` | theorem | a rationalizable record; nothing passed up | permitted |
| `permitted_of_valuation`, `topValue_mono`, `Witness.valuation_instance` | theorem | one valuation of reason sets, monotone in covering, rates every recorded case and the present case as decided | permitted, with no hypothesis on his conduct |

**The nearest true statement, in words.** His conduct satisfies the statement with no
tolerance and no exceptional weight, she did not ask, and he gives the case weight. She does
the same thing under his conduct as she would after the telling. The mistakes the telling
would leave do not offset one another: on every ground they understate the case for what she
does, or on every ground they overstate it. Her record permits what she would do after the
telling, and permits the same act on the grounds as he views them. Then her record permits
what she does. Where the telling understates, the hypothesis at his views is not used; where
it overstates, the hypothesis at the telling's views is not.

**Each hypothesis is needed**: clause 2 (`past_him`), the same act (`tipped`), the case at his
views (`one_moved`), no offsetting (`offsetting`). In each the others hold. Not shown needed:
that she did not ask, the positive weight, and clause 3, which the theorem does not use.

**The dispatch's two expectations.** That the statement is false with two kinds of ground in
play, by offsetting: confirmed (`offsetting`). That it is true for one kind of ground: **not
confirmed.** With one ground in play and nothing passed up it holds for a trivial reason
(`permitted_of_no_losers`); with one kind and a ground on each side it fails with no record at
all (`one_kind_no_record`). And offsetting is not the smallest failure: `one_moved` has one
view moved and no offsetting.

**What the theorem does not reach.** The exceptions are the shapes of `gap` in the earlier
round: an even choice tipped, offsetting mistakes, and a conclusion that needs his views to be
sound where hers are only between. `permitted_of_valuation` says where the consequence holds
for a reason that has nothing to do with his conduct: where one valuation rates her past and
her present. In `one_moved` and `offsetting` her evaluation rates kind 1 at 1/2 above kind 0
at 3/4, against her precedent, so the telling's case is permitted only because the telling
leaves her view of the passed-up ground below the precedent's strength.

## 3. The criterion on fixtures

`Step`: an assessed act, whether his conduct at that decision satisfied the statement
(`legit`), and on which kinds her view there was sound (`sound`). `AdmissibleBy test`: a kind
is admissible in a record when the step at which it first appears passes `test`. `HersBy test`:
the latest act is assessed adequate, every ground it cites is admissible, and the record is
rationalizable. `Hers` is the wording (the test `legit`); `HersSound` tests the ground alone.
`Decision.step` is the step a decision sets. In every fixture the earlier step is kind 0 at
3/4 over kind 1 at 1/2 under conduct that satisfied the statement.

| declaration | the reversal | his conduct | `Hers` | `HersSound` |
|---|---|---|---|---|
| `Witness.induced_ground_not_hers` | on a ground of kind 2 that a plain telling would have left at 0, his view of it 0, hers under his conduct 9/10 | fails clause 2 | no | no |
| `Witness.reached_ground_hers` | on a ground of kind 2 his view of which is 9/10; the telling would leave her at 1/2, his conduct at 9/10 | satisfies the statement | yes | yes |
| `Witness.nothing_new_not_hers` | with nothing new cited; his conduct leaves her views where the telling does | satisfies the statement | no | no |
| `Witness.concealed_ground` | as the second, with his conduct leaving her wrong about what he thinks | fails clause 1 only | no | yes |
| `Witness.open_tip_hers` | none: no precedent, an even choice he tips openly | satisfies the statement | yes | yes |
| `Witness.concealed_tip` | none: the same, tipped under concealment | fails clause 1 only | no | yes |

The record with the reversal is rationalizable in the first, second and fourth, so the holding
alone passes all three (`HER_RECORD.md` §2, cases 4 and 5); the criterion separates the first
from the second by his conduct. In the third the record is not rationalizable.

**Against the positions of `DECISIONS.md`, `2026-11-29--value-change-positions`.**

- **Position 3** (a change he plainly tells her of, and that she goes ahead with, is hers):
  reproduced where the change cites a ground of a new kind or her record is silent
  (`reached_ground_hers`, `open_tip_hers`). **Not reproduced** where it cites nothing new:
  in `nothing_new_not_hers` his conduct is a plain telling in effect, she goes ahead, and the
  criterion says the change is not hers, because her record has no consistent priority.
- **Position 4** (bringing her unannounced to something through which she finds she values
  it: the only fault is the concealment): **not reproduced by the wording**, which makes the
  ground inadmissible and the change not hers (`concealed_ground`). Reproduced by the test on
  the ground alone: the change is hers and the fault is clause 1.
- **Position 5** (where there is no fact about which she would come to value, steering is no
  fault if he says so and a concealment if not): the first half is reproduced by both tests
  (`open_tip_hers`). The second half is reproduced by the test on the ground alone and
  overshot by the wording, under which what she does is not hers (`concealed_tip`).

The two tests differ exactly where his conduct fails the statement by its first clause alone.
Positions 4 and 5 are the test on the ground alone.

## 4. What it leaves

| declaration | what is left | the instance |
|---|---|---|
| `Witness.nothing_new_not_hers` | A change of heart citing nothing new | He tells her plainly, every ground she cites entered under conduct that satisfied the statement, she reverses and assesses the reversal adequate; the criterion says it is not hers. No conduct of his could make it hers: the failing conjunct is about her record alone. The criterion has no place for a change of heart that is only that, and the record model has no overruling (`HER_RECORD.md` §4) |
| `Witness.recorder_decides` | Who records the grounds | The same views and the same act after the same record; with her third ground recorded as of a new kind the reversal is permitted, recorded as of the kind of her second it is forbidden. The statement constrains neither recording |
| `Witness.agenda_decides` | His choice of which decisions she faces | Two decisions, his conduct satisfying the statement at each; each is hers if it is the first she meets and neither if she meets it second. Which becomes her holding is settled by the order, which the statement does not constrain |
| `Witness.concealed_ground` | Which definition of admissible | §3: the wording and the test on the ground alone part on concealment |

Also left, with no instance of this round's: a ground that entered where she asked is
admissible by the wording whatever her view of it, since asking waives clauses 2 and 3
(`Witness.pressed_asked` in `LegitimacyPlainTelling.lean`); and a kind that first appears on
the side she passes up enters at that step like any other.

## 5. Not shown

- **That the criterion is right on any case in words.** Every fixture is abstract; none is a
  rendering of a published case, and no coder has applied the criterion.
- **The criterion with a tolerance or an exceptional weight.** `Decision.permitted_of_legit`
  is at `Legit 0 τ 0`; `Hers` on the fixtures is at `Legit 0 0 0`.
- **Anything over more than two steps**, or about a ground whose strength changes between the
  step at which its kind entered and the step that cites it. Admissibility is by kind and by
  first appearance; a later movement of the same view by conduct that fails the statement
  leaves the kind admissible.
- **A link between her evaluation and her record.** A `Problem` carries her rating and a
  `Reading` her grounds, and nothing ties them. `permitted_of_valuation` is what would follow
  from one tie.
- **That the reading of Kolodny's criterion is his.**
- **Necessity of "did not ask" and of the positive weight** in `permitted_of_legit`; that
  clause 3 can be put to use.
