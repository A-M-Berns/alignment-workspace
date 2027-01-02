---
id: design.act-switch-not-worse.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.ConductWindow.switch_not_worse
hypotheses: unread
size: S
size_reason: "one declaration against the registry"
version: 1
author: "@claude-fable-5-2"
registry_id: design.act-switch-not-worse
---
## Statement
The declaration Workspace.Deference.Contrib.ConductWindow.switch_not_worse is accepted by the Lean kernel in the repository's Lean library.

## Source
projects/normativity/CLAIMS.md, entry `design.act-switch-not-worse` (class lean-proved, status active, origin round 2027-01-02-conduct-window-and-her-act; answers item 232).
Documentation: verification: projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/QUESTIONS.md; context: projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/STATEMENT.md.
The signature of `Workspace.Deference.Contrib.ConductWindow.switch_not_worse` (theorem) in lean/Workspace/Deference/Contrib/ConductWindow.lean, verbatim, binders included (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    {A : Type*} [Fintype A] [DecidableEq A] {B : Type*} [Fintype B]
        (Tm : A → TBet) {PA : History} {DPA : DeductiveProcess} {s : ℕ → Bool} {cell : ℕ → A}
        (hr : ∀ c k, (Tm c).r k = true ↔ (s k = true ∧ cell k = c))
        (hyp : ∀ c, (Tm c).Hyp PA DPA)
        (hne : ∀ c (up : Bool) j, j < (Tm c).lag + 1 → ∀ ε : ℚ, 0 < ε → ε ≤ 1 / 6 →
          ¬ (((Tm c).acct up j).trader ε).Exploits PA DPA)
        (st : A → ℝ) {δ : ℝ} (hδ : 0 < δ) (Jm Jh v : ℕ → B → ℝ) (c b : ℕ → B)
        (hb : ∀ k a, Jm k a ≤ Jm k (b k))
        (hst : ∀ k, s k = true →
          st (cell k) = stake δ (spread (Jh k) (c k) (b k) - spread (Jm k) (c k) (b k)))
        (hy : ∀ k, s k = true → (Tm (cell k)).Ym k = (1 + spread (v k) (c k) (b k)) / 2) :
        SubLin (fun k => ι s k * |st (cell k)|)
          (fun k => ι s k * (-(st (cell k) * spread (v k) (c k) (b k)) / 2 -
              |st (cell k)| * gap (Jh k) (c k) / 2) -
            ι s k * leak (st (cell k))
              ((Tm (cell k)).forecast PA k - (1 + spread (Jh k) (c k) (b k)) / 2))
