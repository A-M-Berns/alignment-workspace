---
id: called-off-bet.unbiased-on-realised-occasions.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.CalledOffBet.Bet.unbiased
hypotheses: unread
size: S
size_reason: "one declaration against the registry"
version: 1
author: "@claude-fable-5-2"
registry_id: called-off-bet.unbiased-on-realised-occasions
---
## Statement
The declaration Workspace.Deference.Contrib.CalledOffBet.Bet.unbiased is accepted by the Lean kernel in the repository's Lean library.

## Source
projects/normativity/CLAIMS.md, entry `called-off-bet.unbiased-on-realised-occasions` (class lean-proved, status active, origin round 2026-12-05-two-inductor-representation; answers item 187).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/CURRENT.md; context: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REPRESENTATION.md.
The signature of `Workspace.Deference.Contrib.CalledOffBet.Bet.unbiased` (theorem) in lean/Workspace/Deference/Contrib/CalledOffBet.lean, verbatim, binders included, after the section variables in scope (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    variable (B : Bet)
    variable (P : History)
    variable {B P} {DP : DeductiveProcess}

    (h : B.Hyp P DP)
        (hne : ∀ (up : Bool) (ε : ℚ), 0 < ε → ε ≤ 1 / 6 → ¬ (B.calledOff up ε).Exploits P DP) :
        LimsupLE (savg B.r (fun k => ι B.y k - B.forecast P k)) 0 ∧
          LimsupLE (savg B.r (fun k => B.forecast P k - ι B.y k)) 0
