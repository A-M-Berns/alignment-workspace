/-
# The chain from her judgment to what is done: the pointwise inequality and its averages

Round `projects/normativity/legitimacy/rounds/2026-12-07-composition/`
(`prompts/2026-12-07-composition/PROMPT-followup-2.md`, §2 C 6); the page proofs are `CHAIN.md`
§2 of that directory.

**The setting.**  At an occasion there are three payoffs of one decision problem at the
occasion's outcome: `uS`, of the act the declared selector gives on her report; `uC`, of the
act she authorises; `uA`, of the act implemented.  `short a b` is the shortfall of `b` below
`a`, the positive part of `a - b`.  The shortfall of her say below her judgment is
`short uS uC`, and of what is done below her say `short uC uA`.

**The results.**  `chain_pt`: at every occasion the payoff of what is done is at least the
payoff of the selector's act less the two shortfalls.  `chain_avg`: the same for sums with
non-negative weights over a finite sample.  `chain_limit`: for sequences, if the selector's
quantity is eventually at least `-εT - η` and the two shortfall averages are eventually at
most `εC + η` and `εF + η`, for every `η > 0`, and the pointwise inequality holds at every
`n`, then the quantity of what is done is eventually at least `-εT - εC - εF - η`.  `chain`:
the two together, for weighted finite samples indexed by `n` and a comparison sequence `ref`.
The clauses with `η` are the statements "the limit inferior is at least" and "the limit
superior is at most" written out.

**What this does not establish.**  That any run meets the three hypotheses: the first is the
conclusion of the round's Proposition T4 in payoffs, with its own hypotheses, and the other
two are bounds on observed shortfalls that nothing in the composed rule supplies in general.
Anything where the shortfalls are not observed, or about one occasion.  Names are provisional
(`AGENTS.md` standard 6).
-/
import Workspace.Deference.Contrib.TrustPreservation

namespace Workspace.Deference.Contrib.ChainPreservation

open Finset Filter

/-- The shortfall of `b` below `a`. -/
noncomputable def short (a b : ℝ) : ℝ := max (a - b) 0

theorem short_nonneg (a b : ℝ) : 0 ≤ short a b := le_max_right _ _

/-- **The chain at one occasion.**  What is done pays at least what the selector's act pays,
less the shortfall of her say below her judgment and of what is done below her say. -/
theorem chain_pt (uS uC uA : ℝ) : uS - short uS uC - short uC uA ≤ uA := by
  have h1 : uS - uC ≤ short uS uC := le_max_left _ _
  have h2 : uC - uA ≤ short uC uA := le_max_left _ _
  linarith

/-- **The chain over a finite sample**, with non-negative weights. -/
theorem chain_avg {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ k ∈ s, 0 ≤ w k)
    (uS uC uA : ι → ℝ) :
    ∑ k ∈ s, w k * uS k - ∑ k ∈ s, w k * short (uS k) (uC k)
        - ∑ k ∈ s, w k * short (uC k) (uA k)
      ≤ ∑ k ∈ s, w k * uA k := by
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun k hk => ?_
  have h := mul_le_mul_of_nonneg_left (chain_pt (uS k) (uC k) (uA k)) (hw k hk)
  calc w k * uS k - w k * short (uS k) (uC k) - w k * short (uC k) (uA k)
      = w k * (uS k - short (uS k) (uC k) - short (uC k) (uA k)) := by ring
    _ ≤ w k * uA k := h

/-- **The chain in the limit.**  `T n`, `C n`, `F n`, `P n`: the selector's quantity, the two
shortfall averages and the quantity of what is done, at stage `n`. -/
theorem chain_limit {T C F P : ℕ → ℝ} {εT εC εF : ℝ}
    (hpt : ∀ n, T n - C n - F n ≤ P n)
    (hT : ∀ η > 0, ∀ᶠ n in atTop, -εT - η ≤ T n)
    (hC : ∀ η > 0, ∀ᶠ n in atTop, C n ≤ εC + η)
    (hF : ∀ η > 0, ∀ᶠ n in atTop, F n ≤ εF + η) :
    ∀ η > 0, ∀ᶠ n in atTop, -εT - εC - εF - η ≤ P n := by
  intro η hη
  have h3 : 0 < η / 3 := by positivity
  filter_upwards [hT _ h3, hC _ h3, hF _ h3] with n h1 h2 h4
  linarith [hpt n]

/-- **The chain theorem, for weighted samples.**  `s n` is the sample at stage `n` with
weights `w n`; `ref n` is the comparison rule's average payoff on the reference sample.  If
the selector's average payoff less `ref` is in the limit at least `-εT`, and the two shortfall
averages are in the limit at most `εC` and `εF`, then the average payoff of what is done less
`ref` is in the limit at least `-εT - εC - εF`. -/
theorem chain {ι : Type*} (s : ℕ → Finset ι) (w : ℕ → ι → ℝ)
    (hw : ∀ n, ∀ k ∈ s n, 0 ≤ w n k) (uS uC uA : ι → ℝ) (ref : ℕ → ℝ) {εT εC εF : ℝ}
    (hT : ∀ η > 0, ∀ᶠ n in atTop, -εT - η ≤ ∑ k ∈ s n, w n k * uS k - ref n)
    (hC : ∀ η > 0, ∀ᶠ n in atTop, ∑ k ∈ s n, w n k * short (uS k) (uC k) ≤ εC + η)
    (hF : ∀ η > 0, ∀ᶠ n in atTop, ∑ k ∈ s n, w n k * short (uC k) (uA k) ≤ εF + η) :
    ∀ η > 0, ∀ᶠ n in atTop, -εT - εC - εF - η ≤ ∑ k ∈ s n, w n k * uA k - ref n :=
  chain_limit (T := fun n => ∑ k ∈ s n, w n k * uS k - ref n)
    (C := fun n => ∑ k ∈ s n, w n k * short (uS k) (uC k))
    (F := fun n => ∑ k ∈ s n, w n k * short (uC k) (uA k))
    (P := fun n => ∑ k ∈ s n, w n k * uA k - ref n)
    (fun n => by
      have h := chain_avg (s n) (w n) (hw n) uS uC uA
      show ∑ k ∈ s n, w n k * uS k - ref n - ∑ k ∈ s n, w n k * short (uS k) (uC k)
          - ∑ k ∈ s n, w n k * short (uC k) (uA k) ≤ ∑ k ∈ s n, w n k * uA k - ref n
      linarith)
    hT hC hF

/-! ## A witness: the hypotheses of `chain` are inhabited -/

namespace Witness

/-- Equal weights on the first `n + 1` occasions. -/
noncomputable def w (n : ℕ) (_ : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- The selector's act pays `1` at every occasion. -/
def uS (_ : ℕ) : ℝ := 1

/-- The act she authorises pays `2/3`. -/
noncomputable def uC (_ : ℕ) : ℝ := 2 / 3

/-- The act implemented pays `5/12`. -/
noncomputable def uA (_ : ℕ) : ℝ := 5 / 12

theorem avg_const (n : ℕ) (c : ℝ) : ∑ _k ∈ range (n + 1), 1 / ((n : ℝ) + 1) * c = c := by
  have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  field_simp

theorem short_C (k : ℕ) : short (uS k) (uC k) = 1 / 3 := by
  unfold short uS uC
  rw [max_eq_left (by norm_num)]
  norm_num

theorem short_F (k : ℕ) : short (uC k) (uA k) = 1 / 4 := by
  unfold short uC uA
  rw [max_eq_left (by norm_num)]
  norm_num

/-- The hypothesis package of `chain` is inhabited: at every occasion the selector's act pays
`1`, her say `2/3` and what is done `5/12`, against a comparison of `1`; the allowances are
`0`, `1/3` and `1/4`, and what is done falls short of the comparison by their sum, `7/12`. -/
theorem inhabited :
    ∀ η > 0, ∀ᶠ n in atTop,
      -(0 : ℝ) - 1 / 3 - 1 / 4 - η ≤ ∑ k ∈ range (n + 1), w n k * uA k - 1 :=
  chain (fun n => range (n + 1)) w (fun n k _ => by unfold w; positivity) uS uC uA
    (fun _ => 1)
    (fun η hη => Eventually.of_forall fun n => by
      have h : ∑ k ∈ range (n + 1), w n k * uS k = 1 := avg_const n 1
      linarith)
    (fun η hη => Eventually.of_forall fun n => by
      have h : ∑ k ∈ range (n + 1), w n k * short (uS k) (uC k) = 1 / 3 := by
        have e : ∑ k ∈ range (n + 1), w n k * short (uS k) (uC k)
            = ∑ _k ∈ range (n + 1), 1 / ((n : ℝ) + 1) * (1 / 3) :=
          sum_congr rfl fun k _ => by simp only [short_C, w]
        rw [e]
        exact avg_const n (1 / 3)
      linarith)
    (fun η hη => Eventually.of_forall fun n => by
      have h : ∑ k ∈ range (n + 1), w n k * short (uC k) (uA k) = 1 / 4 := by
        have e : ∑ k ∈ range (n + 1), w n k * short (uC k) (uA k)
            = ∑ _k ∈ range (n + 1), 1 / ((n : ℝ) + 1) * (1 / 4) :=
          sum_congr rfl fun k _ => by simp only [short_F, w]
        rw [e]
        exact avg_const n (1 / 4)
      linarith)

/-- The bound is attained in the witness: what is done pays `5/12` on average. -/
theorem attained (n : ℕ) : ∑ k ∈ range (n + 1), w n k * uA k - 1 = -(7 / 12 : ℝ) := by
  have h : ∑ k ∈ range (n + 1), w n k * uA k = 5 / 12 := avg_const n (5 / 12)
  rw [h]
  norm_num

end Witness

/-! ## The chain with the opportunity allowance

`CHAIN.md` §2 of the round directory, as restated under
`prompts/2026-12-07-composition/PROMPT-followup-3.md`, §2 A 3.  Beside the three payoffs of an
occasion there is `uB`, the payoff of the best act for the occasion's outcome; `uB - uS` is the
regret of the selector's act.  `refB n` is the average best payoff on the reference sample and
`ref n` the comparison rule's average payoff there.  The first hypothesis is the regret
conclusion of the round's Proposition T4, which asks no balance of the outcome between the two
samples; the second bounds how far the best available payoff under his plans falls below that
on the reference sample.  `chain` is the case in which the two samples' best payoffs agree. -/

/-- **The chain in the limit, with the opportunity term.**  `Rg n`: the regret of acting on her
judgment in his sample less the comparison rule's regret on the reference sample.  `O n`: the
best available payoff on the reference sample less that in his sample. -/
theorem chain_opp_limit {Rg O C F P : ℕ → ℝ} {εT εO εC εF : ℝ}
    (hpt : ∀ n, -Rg n - O n - C n - F n ≤ P n)
    (hR : ∀ η > 0, ∀ᶠ n in atTop, Rg n ≤ εT + η)
    (hO : ∀ η > 0, ∀ᶠ n in atTop, O n ≤ εO + η)
    (hC : ∀ η > 0, ∀ᶠ n in atTop, C n ≤ εC + η)
    (hF : ∀ η > 0, ∀ᶠ n in atTop, F n ≤ εF + η) :
    ∀ η > 0, ∀ᶠ n in atTop, -εT - εO - εC - εF - η ≤ P n := by
  intro η hη
  have h4 : 0 < η / 4 := by positivity
  filter_upwards [hR _ h4, hO _ h4, hC _ h4, hF _ h4] with n h1 h2 h3 h5
  linarith [hpt n]

/-- **The chain theorem with the opportunity allowance, for weighted samples.**  If the regret
of the selector's act in his sample exceeds the comparison rule's regret on the reference
sample by at most `εT` in the limit, the best available payoff in his sample falls below that
on the reference sample by at most `εO`, and the two shortfall averages are at most `εC` and
`εF`, then the average payoff of what is done less the comparison rule's is in the limit at
least `-εT - εO - εC - εF`.  No balance of the outcome between the samples is assumed. -/
theorem chain_opp {ι : Type*} (s : ℕ → Finset ι) (w : ℕ → ι → ℝ)
    (hw : ∀ n, ∀ k ∈ s n, 0 ≤ w n k) (uB uS uC uA : ι → ℝ) (refB ref : ℕ → ℝ)
    {εT εO εC εF : ℝ}
    (hR : ∀ η > 0, ∀ᶠ n in atTop,
      ∑ k ∈ s n, w n k * (uB k - uS k) - (refB n - ref n) ≤ εT + η)
    (hO : ∀ η > 0, ∀ᶠ n in atTop, refB n - ∑ k ∈ s n, w n k * uB k ≤ εO + η)
    (hC : ∀ η > 0, ∀ᶠ n in atTop, ∑ k ∈ s n, w n k * short (uS k) (uC k) ≤ εC + η)
    (hF : ∀ η > 0, ∀ᶠ n in atTop, ∑ k ∈ s n, w n k * short (uC k) (uA k) ≤ εF + η) :
    ∀ η > 0, ∀ᶠ n in atTop,
      -εT - εO - εC - εF - η ≤ ∑ k ∈ s n, w n k * uA k - ref n :=
  chain_opp_limit (Rg := fun n => ∑ k ∈ s n, w n k * (uB k - uS k) - (refB n - ref n))
    (O := fun n => refB n - ∑ k ∈ s n, w n k * uB k)
    (C := fun n => ∑ k ∈ s n, w n k * short (uS k) (uC k))
    (F := fun n => ∑ k ∈ s n, w n k * short (uC k) (uA k))
    (P := fun n => ∑ k ∈ s n, w n k * uA k - ref n)
    (fun n => by
      have h := chain_avg (s n) (w n) (hw n) uS uC uA
      have e : ∑ k ∈ s n, w n k * (uB k - uS k)
          = ∑ k ∈ s n, w n k * uB k - ∑ k ∈ s n, w n k * uS k := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun k _ => by ring
      show -(∑ k ∈ s n, w n k * (uB k - uS k) - (refB n - ref n))
          - (refB n - ∑ k ∈ s n, w n k * uB k)
          - ∑ k ∈ s n, w n k * short (uS k) (uC k)
          - ∑ k ∈ s n, w n k * short (uC k) (uA k) ≤ ∑ k ∈ s n, w n k * uA k - ref n
      rw [e]
      linarith)
    hR hO hC hF

/-! ## A witness in which the opportunity term is attained -/

namespace OppWitness

/-- In his sample the one act pays `0` at every occasion: it is the best act, the selector's,
the one she authorises and the one done. -/
def u0 (_ : ℕ) : ℝ := 0

theorem short_zero (k : ℕ) : short (u0 k) (u0 k) = 0 := by
  unfold short u0
  simp

/-- The hypothesis package of `chain_opp` is inhabited by the moved outcome: one act, paying
`1` at every occasion of the reference sample and `0` at every occasion of his.  Every regret
and both shortfalls are `0`; the opportunity allowance is `1`. -/
theorem inhabited :
    ∀ η > 0, ∀ᶠ n in atTop,
      -(0 : ℝ) - 1 - 0 - 0 - η ≤ ∑ k ∈ range (n + 1), Witness.w n k * u0 k - 1 :=
  chain_opp (fun n => range (n + 1)) Witness.w (fun n k _ => by unfold Witness.w; positivity)
    u0 u0 u0 u0 (fun _ => 1) (fun _ => 1)
    (fun η hη => Eventually.of_forall fun n => by
      have h : ∑ k ∈ range (n + 1), Witness.w n k * (u0 k - u0 k) = 0 := by simp [u0]
      linarith)
    (fun η hη => Eventually.of_forall fun n => by
      have h : ∑ k ∈ range (n + 1), Witness.w n k * u0 k = 0 := by simp [u0]
      linarith)
    (fun η hη => Eventually.of_forall fun n => by
      have h : ∑ k ∈ range (n + 1), Witness.w n k * short (u0 k) (u0 k) = 0 := by
        simp [short_zero]
      linarith)
    (fun η hη => Eventually.of_forall fun n => by
      have h : ∑ k ∈ range (n + 1), Witness.w n k * short (u0 k) (u0 k) = 0 := by
        simp [short_zero]
      linarith)

/-- The bound is attained: what is done pays `0` against a comparison of `1`. -/
theorem attained (n : ℕ) : ∑ k ∈ range (n + 1), Witness.w n k * u0 k - 1 = -(1 : ℝ) := by
  have h : ∑ k ∈ range (n + 1), Witness.w n k * u0 k = 0 := by simp [u0]
  rw [h]
  norm_num

end OppWitness

end Workspace.Deference.Contrib.ChainPreservation

#print axioms Workspace.Deference.Contrib.ChainPreservation.short_nonneg
#print axioms Workspace.Deference.Contrib.ChainPreservation.chain_pt
#print axioms Workspace.Deference.Contrib.ChainPreservation.chain_avg
#print axioms Workspace.Deference.Contrib.ChainPreservation.chain_limit
#print axioms Workspace.Deference.Contrib.ChainPreservation.chain
#print axioms Workspace.Deference.Contrib.ChainPreservation.Witness.avg_const
#print axioms Workspace.Deference.Contrib.ChainPreservation.Witness.short_C
#print axioms Workspace.Deference.Contrib.ChainPreservation.Witness.short_F
#print axioms Workspace.Deference.Contrib.ChainPreservation.Witness.inhabited
#print axioms Workspace.Deference.Contrib.ChainPreservation.Witness.attained
#print axioms Workspace.Deference.Contrib.ChainPreservation.chain_opp_limit
#print axioms Workspace.Deference.Contrib.ChainPreservation.chain_opp
#print axioms Workspace.Deference.Contrib.ChainPreservation.OppWitness.short_zero
#print axioms Workspace.Deference.Contrib.ChainPreservation.OppWitness.inhabited
#print axioms Workspace.Deference.Contrib.ChainPreservation.OppWitness.attained
