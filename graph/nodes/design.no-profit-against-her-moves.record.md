---
id: design.no-profit-against-her-moves.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.ConductWindow.against_subLin
hypotheses: unread
size: S
size_reason: "one declaration against the registry"
version: 1
author: "@claude-fable-5-2"
registry_id: design.no-profit-against-her-moves
---
## Statement
The declaration Workspace.Deference.Contrib.ConductWindow.against_subLin is accepted by the Lean kernel in the repository's Lean library.

## Source
projects/normativity/CLAIMS.md, entry `design.no-profit-against-her-moves` (class lean-proved, status active, origin round 2027-01-02-conduct-window-and-her-act; answers item 232).
Documentation: verification: projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/QUESTIONS.md; context: projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/STATEMENT.md.
The signature of `Workspace.Deference.Contrib.ConductWindow.against_subLin` (theorem) in lean/Workspace/Deference/Contrib/ConductWindow.lean, verbatim, binders included (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    {A : Type*} [Fintype A] [DecidableEq A] (Tm : A → TBet)
        {PA : History} {DPA : DeductiveProcess} {s : ℕ → Bool} {cell : ℕ → A}
        (hr : ∀ c k, (Tm c).r k = true ↔ (s k = true ∧ cell k = c))
        (hyp : ∀ c, (Tm c).Hyp PA DPA)
        (hne : ∀ c (up : Bool) j, j < (Tm c).lag + 1 → ∀ ε : ℚ, 0 < ε → ε ≤ 1 / 6 →
          ¬ (((Tm c).acct up j).trader ε).Exploits PA DPA)
        (st sc : A → ℝ) {Mc : ℝ} (hMc : 0 ≤ Mc) (hs : ∀ c, |sc c| ≤ Mc * |st c|)
        (hsa : ∀ c, sc c * st c ≤ 0)
        (Qh y : ℕ → ℝ) (hy : ∀ k, s k = true → (Tm (cell k)).Ym k = y k) :
        SubLin (fun k => ι s k * |sc (cell k)|)
          (fun k => ι s k * (sc (cell k) * (y k - Qh k)) -
            Mc * (ι s k * leak (st (cell k)) ((Tm (cell k)).forecast PA k - Qh k)))
