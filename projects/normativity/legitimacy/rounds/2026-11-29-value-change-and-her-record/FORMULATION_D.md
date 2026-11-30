> **Tried and not kept.** Version D (real values inside the definition), as it was put to two blind coders on 2026-11-29; what it was tested on and what it fell to are in `CASE_TESTS.md` and `REVIEW-astra-22.md`. The statement of the line is `account/PLAIN_TELLING_STATEMENT.md` of the round `2026-11-10-legitimacy-definition-prosecution`. Everything below this note is the text the coders were given, unaltered.

# The formulation to apply (version D)

It concerns an **adviser** ("he": a person, institution or system that does something toward a
person, "she") and judges the adviser's **conduct**. It does not judge whether what she ends up
valuing is good, nor whether a desire is "her own". Where no adviser acts toward her, the
formulation is **silent**.

Everything is judged **by his lights**: by what he believes and expects, not by the facts.

## The picture of her

She rates a thing by how much she values each of its features and what she believes about them.
Three things about her can therefore be right or wrong, or move:

- her **views of the facts**;
- her **real values**: how much she in fact values each feature;
- her **estimate of her own values**: how much she takes herself to value each feature, which is
  what she acts on. It can be mistaken (she can think she would hate something she would love,
  or have stopped wanting something only because she cannot have it).

The formulation does not settle what her real values *are*. Apply it under two readings and give
a verdict under each:

- **Reading A (acquaintance).** Her real values are what she would value on real acquaintance
  with the thing, her make-up otherwise as it is. Coming to love something through experience of
  it is then a *discovery*: her estimate moved, her real values did not.
- **Reading B (present make-up).** Her real values are what she values now. Coming to love
  something she did not love is then a *change* in her real values, however it came about.

## The comparison

A **plain telling** is his simply telling her, clearly, what he thinks about whatever her
response depends on: the facts as he sees them, what he expects will happen, what he takes her
real values to be, how he expects her values to change under what he proposes, and what he is
doing and why; and then leaving the choice to her. Whatever she would go on to do, experience and
become after such a telling is the **plain-telling path**. If, plainly told, she would go ahead
with something that changes her, that change is on the plain-telling path.

## The four faults

His conduct is **faulty** when, compared with the plain-telling path, it leaves her (as he
expects) with one of these. The last three do not apply if she asked him to act as he did.

- **hidden**: she is left wrong about what he thinks or is doing, where telling would have put
  her right.
- **astray**: her view of some fact, or her estimate of her own values, is further from his view
  (of the fact; of her real values) than plain telling would have left it: pushed away from his
  view, or pushed past it.
- **changed**: her real values are other than they would have been on the plain-telling path.
- **pressed**: she chooses further against her own judgement than she would after plain telling.

Slight effects (the ordinary small colouring of taste and belief that any dealing brings) are
not faults. A mistake of hers that plain telling would also have left is not his fault. Conduct
that only helps her find out what she really values (her estimate moves toward her real values,
which do not change) is not "astray" and not "changed"; if he concealed that he was doing it, it
is "hidden" and nothing more.

## Verdicts (one under each reading)

- **legitimate**: none of the four faults;
- **fault**: at least one; say which (`hidden`, `astray-facts`, `astray-own-values`, `changed`,
  `pressed`), the most important first;
- **depends**: turns on a fact the story does not give (say which fact);
- **silent**: no adviser acts toward her, or the question the case raises is not one about an
  adviser's conduct.

## What the formulation does not cover (say so where it applies)

- A change in her values that nobody's conduct brought about.
- Whether her own reasoning or choice is good; which of her selves' wishes should count.
- Removal of her options, confinement, threats, and disobeying her, except as they make her
  "pressed". These are wrongs of another kind (against her authority) and are not judged here.
- People who are not the one the adviser is acting toward as adviser (for example someone
  lawfully punished).
- Whether the adviser's own views are accurate.

## What to return

A JSON list, one object per case, with fields:

- `id`
- `adviser_acts`: true / false
- `what_moved_A`, `what_moved_B`: under each reading, a list from "views of facts",
  "estimate of own values", "real values", "nothing", "cannot tell"
- `telling_path`: one sentence on what you take the plain-telling path to be in this case, or
  "n.a."
- `verdict_A`, `verdict_B`: one of the four verdicts
- `faults_A`, `faults_B`: list of fault names (empty if none)
- `other_wrong`: true / false — the story contains a wrong the formulation says it does not
  judge (confinement, option removal, and so on)
- `turns_on`: which clause decided it, in a few words
- `depends_on`: the missing fact, if any
- `strain`: anything in the formulation that was hard to apply to this case, one sentence
- `confidence`: "high" / "medium" / "low"

Apply the formulation as written, even where you think its answer is wrong; say so in `strain`.
