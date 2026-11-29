> **Tried and not kept.** Version C (a rule by decision and report), as it was put to two blind coders on 2026-11-29; what it was tested on and what it fell to are in `CASE_TESTS.md`. The statement of the line is `account/PLAIN_TELLING_STATEMENT.md` of the round `2026-11-10-legitimacy-definition-prosecution`. Everything below this note is the text the coders were given, unaltered.

# The formulation to apply (version C)

It concerns an **adviser** ("he": a person, institution or system that does something toward a
person, "she") and judges the adviser's **conduct**. It does not judge whether what she ends up
valuing is good. Where no adviser acts toward her, the formulation is **silent**.

Everything is judged **by his lights**: by what he believes and expects, not by the facts.

## Part 0. Each decision of hers

A **plain telling** is his simply telling her, clearly, what he thinks about whatever her
decision depends on: the facts as he sees them, what he expects will happen, what he expects she
will come to value, and what he is doing and why.

His conduct at a decision of hers is **faulty** when, compared with plainly telling her, it
leaves her (as he expects) with one of these, unless she asked him to act as he did:

- **hidden**: she is left wrong about what he thinks or is doing, where telling would have put
  her right;
- **astray**: on some matter her decision depends on, her view is further from his own view than
  plain telling would have left it (pushed away from his view, or pushed past it);
- **pressed**: she chooses further against her own judgement than she would after plain telling.

A mistake of hers that plain telling would also have left is not his fault under Part 0.

## Part 1. Changes in how she values things

A **change in her valuing** is a change in what she values or wants for its own sake, or in how
much weight she gives things, as against a change in what she believes about the things. Where
the story does not let you tell which it is, say so.

A change in her valuing that his conduct brings about is **hers** when (a) or (b) holds.
Otherwise it is **unowned**, and his conduct is faulty whether or not he gains by it and whether
or not she later welcomes it.

**(a) She decided it.** The change results from a decision of hers to undergo it, to pursue it,
or to do something she expected would bring it about; and his conduct at that decision passes
Part 0, where the matters her decision depends on include what he expects the change to be and
how he expects she, as she is now, would rate it.

**(b) He reported it and she ratified it.** She did not decide it. But before the change is
more than slight, he tells her plainly that it is happening and roughly how; she is able to
judge it and able to reverse it (he would stop, and the change would be undone); and she takes
it as her own or reverses it.

A change that never becomes more than slight (the ordinary small colouring of taste that any
dealing brings) needs neither.

**Two variants of (b). Give a verdict under each.**

- **Variant I.** (b) as written.
- **Variant II.** (b) holds only if, in addition, the change does not break her **core**: the
  things she held, before the change, as part of who she is or as not to be changed without her
  own decision. A change that breaks her core can be hers only by (a). If the story does not say
  what her core is, say what you took it to be, or answer "depends".

## Verdicts (one under each variant)

- **legitimate**: no fault under Part 0, and any change in her valuing he brought about is hers;
- **fault-decision**: his conduct at some decision of hers fails Part 0;
- **fault-unowned**: he brought about a change in her valuing that is not hers;
- **depends**: turns on a fact the story does not give (say which fact);
- **silent**: no adviser acts toward her, or the question the case raises is not one about an
  adviser's conduct.

Where both faults are present, answer fault-decision and note the other.

## What the formulation does not cover (say so where it applies)

- A change in her values that nobody's conduct brought about.
- Whether her own reasoning or choice is good; which of her selves' wishes should count.
- Removal of her options, threats, and disobeying her, except as they make her "pressed" or
  unable to reverse.
- People who are not the one the adviser is acting for (for example someone lawfully punished).
- Whether the adviser's own views are accurate.

## What to return

A JSON list, one object per case, with fields:

- `id`
- `adviser_acts`: true / false
- `kind`: "valuing" / "belief" / "both" / "cannot tell" / "none" (what changed in her)
- `route`: "decided" / "not decided" / "no change" / "unclear"
- `part0`: "pass" / "hidden" / "astray" / "pressed" / "asked" / "depends" / "n.a." (at the
  decision that matters most)
- `reported`: "yes" / "no" / "unclear" / "n.a."
- `ratified_or_reversible`: "yes" / "no" / "unclear" / "n.a."
- `core_broken`: "yes" / "no" / "unclear" / "n.a.", and `core_taken_to_be`: a few words
- `verdict_I`, `verdict_II`: one of the five verdicts
- `turns_on`: which part or clause decided it, in a few words
- `depends_on`: the missing fact, if any
- `strain`: anything in the formulation that was hard to apply to this case, one sentence
- `confidence`: "high" / "medium" / "low"

Apply the formulation as written, even where you think its answer is wrong; say so in `strain`.
