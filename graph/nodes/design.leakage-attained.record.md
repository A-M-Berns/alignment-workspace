---
id: design.leakage-attained.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.LeakageHarm.leakage_attained
hypotheses: unread
size: S
size_reason: "one declaration against the registry"
version: 1
author: "@claude-fable-5-2"
registry_id: design.leakage-attained
---
## Statement
The declaration Workspace.Deference.Contrib.LeakageHarm.leakage_attained is accepted by the Lean kernel in the repository's Lean library.

## Source
projects/normativity/CLAIMS.md, entry `design.leakage-attained` (class lean-proved, status active, origin round 2027-01-02-conduct-window-and-her-act; answers item 235).
Documentation: verification: projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/LEAKAGE.md; context: projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/STATEMENT.md.
The signature of `Workspace.Deference.Contrib.LeakageHarm.leakage_attained` (theorem) in lean/Workspace/Deference/Contrib/LeakageHarm.lean, verbatim, binders included (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    {A : Type*} [Fintype A] [DecidableEq A] (Tm : A → TBet) {PA : History}
        {DPA : DeductiveProcess} {s : ℕ → Bool} {cell : ℕ → A}
        (hr : ∀ c k, (Tm c).r k = true ↔ (s k = true ∧ cell k = c))
        (hyp : ∀ c, (Tm c).Hyp PA DPA) (pc Qc : A → ℚ) {κ : ℚ} (hκ : 0 < κ) {θ : ℝ} (hθ : 0 < θ)
        (hd : ∀ c, (pc c : ℝ) ≠ (Qc c : ℝ) → θ < |(Qc c : ℝ) - (pc c : ℝ)|)
        (hne : ∀ c up, WNoExploit (Tm c) (Wat (Tm c) κ (pc c) (Qc c))
          (rank_Wat (Tm c) κ (pc c) (Qc c)) PA DPA up)
        (y : ℕ → ℝ) (hy : ∀ k, s k = true → (Tm (cell k)).Ym k = y k) :
        SubLin
          (fun k => ι s k *
            (2 * (Wat (Tm (cell k)) κ (pc (cell k)) (Qc (cell k)) k).denote PA))
          (fun k => ι s k *
              (lk (pc (cell k)) (Qc (cell k)) ((Tm (cell k)).forecast PA k) - 2 * θ - (κ : ℝ) / 2) -
            ι s k *
              (-((Wat (Tm (cell k)) κ (pc (cell k)) (Qc (cell k)) k).denote PA *
                  hsw (pc (cell k)) (Qc (cell k)) (tat (pc (cell k)) (Qc (cell k)) θ)) *
                (y k - tat (pc (cell k)) (Qc (cell k)) θ)))
