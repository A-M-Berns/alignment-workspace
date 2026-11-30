# Her record: a proposal, with fixtures

**A proposal.** Nothing here is registered, and nothing is a clause of the statement of
legitimacy. The Lean is `lean/Workspace/Deference/Contrib/LegitimacyRecord.lean`, namespace
`Workspace.Deference.Contrib.LegitimacyRecord`; it imports
`lean/Workspace/Normativity/Contrib/AssessedConduct.lean` and
`lean/Workspace/Deference/Contrib/LegitimacyChoice.lean`, is kernel-checked, and ends with
`#print axioms` on each of its 24 theorems and on 8 definitions, each auditing to
`[propext, Classical.choice, Quot.sound]` or to nothing. Rerun:
`~/.claude/scripts/safe-lake.sh build Workspace.Deference.Contrib.LegitimacyRecord` from `lean/`
(in CI, the `lean` job); `python3 run.py` here checks that every declaration named in a table
below is in the file. All names are provisional.

## 1. The proposal

What she really values is the **holding of her assessed past**: the priority among sets of
reasons fixed by the decisions on her record together with her own assessment of each. The
objects are those of `PrecedentConstraint.lean`, `PrecedentHolding.lean` and
`AssessedConduct.lean`. A reason has a kind and a strength. A case is the reasons that
prevailed over the reasons that were outweighed. One reason set *covers* another when it has,
for each reason of the other, a reason of the same kind at least as strong. A record is
*rationalizable* when one strict order contains every case's decision, read as: whatever covers
the winners is above whatever the losers cover. A new decision is *permitted* when the record
stays rationalizable with it. An assessed act carries her verdict: assessed adequate, its
grounds are the winners; assessed a shortfall, the losers.

## 2. The six cases

Reasons of kind 0, 1 and 2. The earlier decision throughout: kind 0 at 3/4 over kind 1 at 1/2.
The predictions were written by the dispatching session before any encoding, and each came out
as predicted.

| declaration | case | what it shows |
|---|---|---|
| `sour_forbidden`, `climb_permitted` | 1. Giving up a want | Reversing with nothing new cited is forbidden by her holding; reversing on a ground of kind 2 is permitted |
| `silent_then_settled` | 2. No precedent | Each of two opposite decisions is permitted, and after either the other is not: where her record is silent there is no fact about what she values, and whichever she makes becomes one |
| `record_blocks_discovery_story`, `any_new_ground_permits` | 3. A record of passing something up | Taking it is forbidden, so it cannot be filed as something she valued all along; taking it on a ground of a new kind is permitted, whatever the ground |
| `reversal_breaks_record`, `reversal_with_new_ground_passes` | 4 and 5. A reversal she assesses adequate | With nothing new cited her record has no consistent priority; on a ground of a new kind it passes. A change of heart and a capture are one case base under either description |
| `slip_leaves_values` | 6. A choice she assesses a shortfall | Her conduct is inconsistent with her holding; her record stays rationalizable and the case it gains is the one it had |

## 3. The dictionary

From the objects of the statement (her options, her views of the matters, what she does) to a
case. As definitions:

| declaration | definition |
|---|---|
| `Reading` | What is supplied beside the statement's objects: `grounds`, the matters that are grounds, in the order recorded; `kind`, the kind of each; `side`, the option each supports |
| `Reading.forms` | The grounds she holds at positive strength among those selected, as reasons: the matter's kind at her view of it |
| `Reading.case` | The case she sets in doing `a` with views `str`: the grounds for `a` over the grounds for every other option |
| `Reading.act` | The assessed act: the same two lists with her verdict |
| `Reading.act_proposal` | What she proposes in acting is that case whatever the verdict; assessed adequate it is the case her record keeps |
| `reading_fixture` | The cases of §2 are readings of three matters (`three`) |

**Left to be supplied**, and fixed by nothing in a `Problem`: which matters were in play as
grounds; the kind of each, on which permission turns; which option each supports; her verdict;
and who records all four. Her views in a `Problem` are real numbers and strengths are rational,
so a reading takes her views as rationals. A view at or below zero is not cited. With more than
two options the grounds for all she passes up are one list. A matter that bears on her
evaluation without being a ground of an option (how far his word can be relied on) has no
place in a case.

## 4. Weaknesses

Each weakness the dispatch lists, as an instance or a statement.

| declaration | weakness | finding |
|---|---|---|
| `new_kind_permits`, `new_kind_at_any_strength` | Any ground of a new kind permits a contrary decision | **A theorem, and wider than listed.** Over a rationalizable record, a decision one of whose grounds is of a kind that has been on no losing side, and is not among what it passes up, is permitted, whatever else is true of it. The kind need not be new to the record, only never outweighed; nothing is asked of its strength, and the fixture has it at strength 0 |
| `order_shapes_holding` | The order in which she meets decisions shapes her holding | **An instance.** Of two decisions each permitted at the start, the one met first forbids the other, and the holdings the two orders leave differ. `PrecedentHolding.merged_discord` is the same pair as two records that cannot be merged |
| `verdict_free_where_silent` | Her later verdicts are bound only where her past speaks | **An instance.** After the earlier act, an act on kind 2 against kind 1 leaves her record rationalizable under either assessment. Where her past backs the act a shortfall verdict does not (`AssessedConduct.assessor_bound`) |
| `Decides`, `decides_smul`, `two_weightings_disagree`, `rationalizable_no_weighting`, `residual_unbounded` | The holding is an order and gives no magnitudes | **Instances and a theorem.** `Decides u Γ`: the weighting `u` of kinds rates every recorded case as decided, a reason set's value being the sum of weight times strength. The set of such weightings is closed under positive scaling; two of its members rate a new case oppositely; and for some rationalizable records it is empty, because the holding does not cancel a ground common to both sides and a sum does. Quantified over it, the bounds of `LegitimacyOwnValues.lean` give nothing: with her real weights ranging over a set closed under scaling, the residual of `rating_near_telling` exceeds every bound |
| `forbidden_stays` | Overruling is not modelled | **A theorem.** A decision a record forbids is forbidden by every record containing it. A record only grows, and no case is ever removed or outranked by date |
| `nothing_permitted_after`, `after_endorsed_reversal` | A record with a cycle has no holding and there is no approximate notion | **A theorem and an instance.** After a record that is not rationalizable nothing is permitted; after one reversal she assessed adequate, repeating either decision is forbidden. There is no nearest holding and no count of how far a record is from having one |

## 5. Against the licence of a vocabulary change, and the queued question

**`VocabularyAct.Licensed`.** There a new kind of consideration is a change of vocabulary: a
translation between coordinate systems, licensed when its pullback keeps every row of a
declared protected fragment. In the record model a kind is a constructor argument present from
the start, citing one translates nothing, and no licence is asked: `new_kind_permits` is the
statement that the first appearance of a kind is free. What `Licensed` protects, the model
protects for every continuation by `PrecedentHolding.holding_mono`: the holding only grows, so
no permitted decision unsays a priority already held. The discriminating work `Licensed` does,
refusing a new vocabulary that breaks a protected commitment, has no counterpart here. A
counterpart would need a first citation of a kind to be an act with a protected fragment, and
the holding rendered as rows it could protect. Neither is defined, and no declaration relates
the two files.

**`open--broken-commitment-bars-or-accounts`.** That entry asks whether a change that breaks a
commitment is barred or admitted with the break charged. A reversal with nothing new cited
that she assesses adequate is, in this model, a later stage dropping an earlier commitment and
saying so, which is what the entry says the decision turns on. The objects differ: a
commitment here is a priority of the holding and not a row, and the change is a decision and
not a change of vocabulary. The model implements the reading *bars*, by the definition of
`Permitted` and not by a result: the reversal is forbidden (`sour_forbidden`), endorsed it
leaves no holding (`reversal_breaks_record`), and nothing is permitted after
(`nothing_permitted_after`). It has no *accounted* reading, which would need a charge for a
contrary case, such as the cases that must be set aside to restore a consistent priority; that
is overruling, which is not modelled. The one contrary act it records without loss is one she
assesses a shortfall (`slip_leaves_values`), which keeps the commitment. So it is the same
question, met in other objects, and the model's answer to it is a default, not a finding. This
is added to the queue entry and decides nothing.

## 6. Not shown

- **That her real values are her holding.** The fixtures show what the proposal says of six
  cases; four came out as an account of real values should and two (4 and 5) show it cannot
  tell a change of heart from a capture.
- **That a record can be read off a history.** Every case here is written down as a case.
  §3 names what a reading must supply and nothing supplies it.
- **Anything about magnitudes** beyond §4: no weighting is derived from a record, and the
  additive form of `value` is one choice (it is not monotone in covering when a set has two
  reasons of one kind).
- **A relation between this model and `VocabularyAct`** as a theorem.
- **The necessity of each hypothesis of `new_kind_permits`.**
