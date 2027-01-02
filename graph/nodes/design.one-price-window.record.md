---
id: design.one-price-window.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.ConductWindow.one_price_window
hypotheses: unread
size: S
size_reason: "one declaration against the registry"
version: 1
author: "@claude-fable-5-2"
registry_id: design.one-price-window
---
## Statement
The declaration Workspace.Deference.Contrib.ConductWindow.one_price_window is accepted by the Lean kernel in the repository's Lean library.

## Source
projects/normativity/CLAIMS.md, entry `design.one-price-window` (class lean-proved, status active, origin round 2027-01-02-conduct-window-and-her-act; answers item 232).
Documentation: verification: projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/QUESTIONS.md; context: projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/STATEMENT.md.
The signature of `Workspace.Deference.Contrib.ConductWindow.one_price_window` (theorem) in lean/Workspace/Deference/Contrib/ConductWindow.lean, verbatim, binders included (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    {A : Type*} [Fintype A] [DecidableEq A] (T₀ : TBet) {a b : ℕ → ℕ}
        (ha : StrictMono a) (hb : StrictMono b) (hba : ∀ k, b k ≤ a k) {δ : ℚ} {P : History}
        {DP : DeductiveProcess} (Tm : A → TBet) {PA : History} {DPA : DeductiveProcess}
        {s : ℕ → Bool} {cell : ℕ → A}
        (h : (reday T₀ a ha).Hyp P DP) (hδ : 0 < δ)
        (hnp : ∀ up, WNoExploit (reday T₀ a ha) (Wp (reday T₀ a ha) (reday T₀ b hb) δ)
          (rank_Wp (reday T₀ a ha) (reday T₀ b hb) δ hba) P DP up)
        (hnm : ∀ up, WNoExploit (reday T₀ a ha) (Wm (reday T₀ a ha) (reday T₀ b hb) δ)
          (rank_Wm (reday T₀ a ha) (reday T₀ b hb) δ hba) P DP up)
        (hs : ∀ k, T₀.r k = s k)
        (hr : ∀ c k, (Tm c).r k = true ↔ (s k = true ∧ cell k = c))
        (hyp : ∀ c, (Tm c).Hyp PA DPA)
        (hne : ∀ c (up : Bool) j, j < (Tm c).lag + 1 → ∀ ε : ℚ, 0 < ε → ε ≤ 1 / 6 →
          ¬ (((Tm c).acct up j).trader ε).Exploits PA DPA)
        (st : A → ℝ) (Qh : ℕ → ℝ) (hQh : ∀ k, 0 ≤ Qh k ∧ Qh k ≤ 1)
        (hy : ∀ k, s k = true → (Tm (cell k)).Ym k = T₀.Ym k) :
        SubLin (fun k => ι s k *
            (|st (cell k)| + |aex (reday T₀ a ha) (reday T₀ b hb) δ P k|))
          (fun k => ι s k * (|st (cell k)| * |(Tm (cell k)).forecast PA k - Qh k|) -
            2 * (ι s k * leak (st (cell k)) ((Tm (cell k)).forecast PA k - Qh k)) -
            ι s k * mis (reday T₀ a ha) (reday T₀ b hb) δ P (fun k => st (cell k)) Qh k)
