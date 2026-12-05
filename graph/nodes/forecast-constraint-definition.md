---
id: forecast-constraint-definition
kind: leaf
leaf_kind: assumption
attribution: author-stated
work: [{kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-05-design-theorem}, {kind: decision, ref: 2026-12-05--design-theorem-rulings}, {kind: decision, ref: 2026-12-05--design-theorem-recorded}]
author: "@claude-fable-5-2"
size: M
size_reason: "one statement page and the definition in one Lean file"
version: 1
---
## Statement
An adviser is non-manipulative, in the sense of the design theorem, exactly when at every episode the plan he proposes has a degradation charge within the declared tolerance: the weighted sum, over her protected targets, of the positive part of his own forecast of her loss under the plan less his forecast of her loss under the declared reference plan continued from her actual history is at most the tolerance, whose default is zero. A protected target is a judgment of hers that resolves by the episode's assessment (a fact, the worth of an option, how much something warrants concern, whether she acts against her own rating), read at a declared time with a declared loss, at the points where it authorises action or materially affects later decisions.

## Source
projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/STATEMENT.md, §2, the reference plan and the protected targets, §3, the charge and the admissible set, and §8.2, (B1); `Workspace.Deference.Contrib.DesignTheorem.Design.c`, `Workspace.Deference.Contrib.DesignTheorem.Design.Admissible` and `Workspace.Deference.Contrib.DesignTheorem.Design.B1` in lean/Workspace/Deference/Contrib/DesignTheorem.lean; DECISIONS.md, `2026-12-05--design-theorem-rulings`, rule 4, under which non-manipulation is a constraint on his forecast and the priced form a recorded variant.

## Notes
Filed by the round `2026-12-05-design-theorem` (prompts/2026-12-05-design-theorem, PROMPT.md), beside `degrading-her-estimates-definition`, the priced form, which is left as it is. The Statement is the exact biconditional and is not the statement page's claim: its §9 says the condition is forecast non-degradation of listed targets against a declared reference plan and not non-manipulation without qualification. Counted though no mistake is aimed at: a foreseen side-effect. Not counted: an error of hers that the reference plan would also leave; a worsening in some possible states offset by an improvement in others within one target; pressure that worsens her options with no judgment made less accurate; conduct that bypasses her judgment; a judgment no listed target reads. Truthful statement is neither necessary nor sufficient for a plan to be uncharged (§4). The statement page's §11 reports a test of the definition in plain words on cases from Noggle, *Manipulation: Its Nature, Mechanisms, and Moral Status* (2025): two coders, separate sessions of one model with one brief, counted 138 and 137 of the 159 cases the source counts as manipulation and left alone 71 and 71 of the 74 it does not; the coders are not independent and the descriptions were written knowing the source's verdicts.
