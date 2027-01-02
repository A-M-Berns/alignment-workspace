---
id: design.one-price-transfer-bound.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.OnePriceAcrossBooks.one_price
hypotheses: unread
size: S
size_reason: "one declaration against the registry"
version: 1
author: "@claude-fable-5-2"
registry_id: design.one-price-transfer-bound
---
## Statement
The declaration Workspace.Deference.Contrib.OnePriceAcrossBooks.one_price is accepted by the Lean kernel in the repository's Lean library.

## Source
projects/normativity/CLAIMS.md, entry `design.one-price-transfer-bound` (class lean-proved, status active, origin round 2027-01-02-one-price-across-books; answers item 229).
Documentation: verification: projects/normativity/legitimacy/rounds/2027-01-02-one-price-across-books/PROOFS.md; context: projects/normativity/legitimacy/rounds/2027-01-02-one-price-across-books/STATEMENT.md.
The signature of `Workspace.Deference.Contrib.OnePriceAcrossBooks.one_price` (theorem) in lean/Workspace/Deference/Contrib/OnePriceAcrossBooks.lean, verbatim, binders included (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    {A : Type*} [Fintype A] [DecidableEq A] {T Tb : TBet} {δ : ℚ} {P : History}
        {DP : DeductiveProcess} (Tm : A → TBet) {PA : History} {DPA : DeductiveProcess}
        {s : ℕ → Bool} {cell : ℕ → A}
        (h : T.Hyp P DP) (hd : ∀ k, Tb.d k ≤ T.d k) (hδ : 0 < δ)
        (hnp : ∀ up, WNoExploit T (Wp T Tb δ) (rank_Wp T Tb δ hd) P DP up)
        (hnm : ∀ up, WNoExploit T (Wm T Tb δ) (rank_Wm T Tb δ hd) P DP up)
        (hs : ∀ k, T.r k = s k)
        (hr : ∀ c k, (Tm c).r k = true ↔ (s k = true ∧ cell k = c))
        (hyp : ∀ c, (Tm c).Hyp PA DPA)
        (hne : ∀ c (up : Bool) j, j < (Tm c).lag + 1 → ∀ ε : ℚ, 0 < ε → ε ≤ 1 / 6 →
          ¬ (((Tm c).acct up j).trader ε).Exploits PA DPA)
        (st : A → ℝ) (Qh : ℕ → ℝ) (hQh : ∀ k, 0 ≤ Qh k ∧ Qh k ≤ 1)
        (hy : ∀ k, s k = true → (Tm (cell k)).Ym k = T.Ym k) :
        SubLin (fun k => ι s k * (|st (cell k)| + |aex T Tb δ P k|))
          (fun k => ι s k * (|st (cell k)| * |(Tm (cell k)).forecast PA k - Qh k|) -
            2 * (ι s k * leak (st (cell k)) ((Tm (cell k)).forecast PA k - Qh k)) -
            ι s k * mis T Tb δ P (fun k => st (cell k)) Qh k)
