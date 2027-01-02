---
id: design.leakage-sound.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.LeakageHarm.leakage_sound
hypotheses: unread
size: S
size_reason: "one declaration against the registry"
version: 1
author: "@claude-fable-5-2"
registry_id: design.leakage-sound
---
## Statement
The declaration Workspace.Deference.Contrib.LeakageHarm.leakage_sound is accepted by the Lean kernel in the repository's Lean library.

## Source
projects/normativity/CLAIMS.md, entry `design.leakage-sound` (class lean-proved, status active, origin round 2027-01-02-conduct-window-and-her-act; answers item 235).
Documentation: verification: projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/LEAKAGE.md; context: projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/STATEMENT.md.
The signature of `Workspace.Deference.Contrib.LeakageHarm.leakage_sound` (theorem) in lean/Workspace/Deference/Contrib/LeakageHarm.lean, verbatim, binders included (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    {A : Type*} [Fintype A] [DecidableEq A] (Tm : A → TBet) {PA : History}
        {DPA : DeductiveProcess} {s : ℕ → Bool} {cell : ℕ → A}
        (hr : ∀ c k, (Tm c).r k = true ↔ (s k = true ∧ cell k = c))
        (hyp : ∀ c, (Tm c).Hyp PA DPA) (W : A → ℕ → EF)
        (hW : ∀ c k, (W c k).rank ≤ (Tm c).d k)
        (hw : ∀ c k, 0 ≤ (W c k).denote PA ∧ (W c k).denote PA ≤ 1)
        (hne : ∀ c up, WNoExploit (Tm c) (W c) (hW c) PA DPA up)
        (pc Qc tc : A → ℝ) (y : ℕ → ℝ) (hy : ∀ k, s k = true → (Tm (cell k)).Ym k = y k) :
        SubLin
          (fun k => ι s k *
            (|hsw (pc (cell k)) (Qc (cell k)) (tc (cell k))| * (W (cell k) k).denote PA))
          (fun k => ι s k *
              (-((W (cell k) k).denote PA * hsw (pc (cell k)) (Qc (cell k)) (tc (cell k))) *
                (y k - tc (cell k))) -
            ι s k * ((W (cell k) k).denote PA *
              lk (pc (cell k)) (Qc (cell k)) ((Tm (cell k)).forecast PA k)))
