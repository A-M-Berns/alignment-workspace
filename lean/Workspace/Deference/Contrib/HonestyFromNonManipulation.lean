import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Honesty from non-manipulation: the finite core

Round `2027-01-01-honesty-from-nonmanipulation`; the paper statement is
`projects/normativity/legitimacy/rounds/2027-01-01-honesty-from-nonmanipulation/STATEMENT.md`
(Lemma 0 and Theorem H).  All names are provisional.

On an occasion her price for a yes-or-no answer moves from `a` (her price when nothing of
his reaches her) up to `b`, and he holds the probability `x`.  The bet priced `t` is taken
exactly when her price exceeds `t`; by his probability the move worsens that decision by
`(t - x)₊` for `a ≤ t < b` and leaves every other threshold alone.  The **charge** is the
total over thresholds, with no netting.

* `charge_eq_integral` — the charge identity: `∫ t in a..b, (t - x)₊ = charge a b x`, where
  `charge a b x = ((b - x)₊² - (a - x)₊²) / 2`.
* `charge_eq_zero_iff` — for `a < b` the charge is zero iff `b ≤ x`: her price has moved
  toward his probability and not past it.
* `tangent_le_charge` — `s (b - x)₊ - s²/2 ≤ charge a b x` for `0 ≤ s ≤ b - a`: the tangent
  lines of the convex lower bound of the charge in the overshoot `(b - x)₊`.
* `honesty_of_zero_charge` — finitely many occasions with weights, his probabilities of
  weighted mean `b`, a baseline `a < b`: zero total charge gives `X i = b` on every occasion
  of positive weight.
* `honesty_bound_general` — the finite-sample inequality behind the statement for sequences:
  per-occasion baselines `r i` and prices `q i` with `q i - r i ≥ Δ`, total charge at most
  `α` times the total weight, and `0 < σ ≤ Δ`:
  `∑ w |X - q| ≤ 2 (α/σ + σ/2) ∑ w + |∑ w (X - q)|`.
* `honesty_bound`, `honesty_bound_sqrt`, `honesty_bound_large` — the case of one baseline
  and one price with the weighted mean of `X` equal to `b`: the weighted mean of `|X - b|`
  is at most `2 (α/σ + σ/2)`; at `σ = √(2α) ≤ b - a` that is `2 √(2α)`, and at `σ = b - a`
  it is `2α/(b - a) + (b - a)`.

A downward move is the upward move of `1 - a`, `1 - b`, `1 - x`.  Nothing here is about
markets, calibration over time, or what is in the record: those are on paper.

`Witness` inhabits the hypotheses of `honesty_of_zero_charge` and of `honesty_bound`, the
second with a positive charge.
-/

namespace Workspace.Deference.Contrib.HonestyFromNonManipulation

open Finset

noncomputable section

/-- **The charge** of moving her price from `a` up to `b` when his probability is `x`. -/
def charge (a b x : ℝ) : ℝ := (max (b - x) 0 ^ 2 - max (a - x) 0 ^ 2) / 2

theorem integral_sub_const (a b x : ℝ) :
    ∫ t in a..b, (t - x) = (b ^ 2 - a ^ 2) / 2 - (b - a) * x := by
  have h := intervalIntegral.integral_sub (μ := MeasureTheory.volume)
    (f := fun t : ℝ => t) (g := fun _ : ℝ => x)
    (continuous_id.intervalIntegrable a b) (continuous_const.intervalIntegrable a b)
  simp only [integral_id, intervalIntegral.integral_const, smul_eq_mul] at h
  exact h

theorem integral_pos_part_of_le {a b x : ℝ} (hab : a ≤ b) (hx : x ≤ a) :
    ∫ t in a..b, max (t - x) 0 = (b ^ 2 - a ^ 2) / 2 - (b - a) * x := by
  rw [← integral_sub_const]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hab] at ht
  exact max_eq_left (by linarith [ht.1])

theorem integral_pos_part_of_ge {a b x : ℝ} (hab : a ≤ b) (hx : b ≤ x) :
    ∫ t in a..b, max (t - x) 0 = 0 := by
  have h : ∫ t in a..b, max (t - x) 0 = ∫ _t in a..b, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact max_eq_right (by linarith [ht.2])
  rw [h, intervalIntegral.integral_zero]

/-- **The charge identity.**  The worsening he forecasts, summed over the thresholds her
price crosses, is the charge. -/
theorem charge_eq_integral {a b : ℝ} (x : ℝ) (hab : a ≤ b) :
    ∫ t in a..b, max (t - x) 0 = charge a b x := by
  unfold charge
  rcases le_total x a with hxa | hax
  · rw [integral_pos_part_of_le hab hxa, max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · rcases le_total b x with hbx | hxb
    · rw [integral_pos_part_of_ge hab hbx, max_eq_right (by linarith),
        max_eq_right (by linarith)]
      ring
    · have hint : ∀ c d : ℝ,
          IntervalIntegrable (fun t : ℝ => max (t - x) 0) MeasureTheory.volume c d :=
        fun c d =>
          (((continuous_id.sub continuous_const).max continuous_const).intervalIntegrable c d)
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint a x) (hint x b),
        integral_pos_part_of_ge hax le_rfl, integral_pos_part_of_le hxb le_rfl,
        max_eq_left (by linarith), max_eq_right (by linarith)]
      ring

theorem charge_nonneg {a b : ℝ} (x : ℝ) (hab : a ≤ b) : 0 ≤ charge a b x := by
  unfold charge
  have h1 : max (a - x) 0 ≤ max (b - x) 0 := max_le_max (by linarith) le_rfl
  have h0 : 0 ≤ max (a - x) 0 := le_max_right _ _
  nlinarith

/-- **Zero charge is "toward his probability and not past it".** -/
theorem charge_eq_zero_iff {a b : ℝ} (x : ℝ) (hab : a < b) : charge a b x = 0 ↔ b ≤ x := by
  unfold charge
  constructor
  · intro h
    by_contra hcon
    rw [not_le] at hcon
    have hb : max (b - x) 0 = b - x := max_eq_left (by linarith)
    rcases le_total (a - x) 0 with ha | ha
    · rw [hb, max_eq_right ha] at h
      nlinarith [mul_pos (sub_pos.2 hcon) (sub_pos.2 hcon)]
    · rw [hb, max_eq_left ha] at h
      nlinarith [mul_pos (sub_pos.2 hab) (by linarith : (0 : ℝ) < (b - x) + (a - x))]
  · intro h
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    norm_num

/-- **The tangent lines of the charge's convex lower bound in the overshoot.** -/
theorem tangent_le_charge {a b s : ℝ} (x : ℝ) (hs0 : 0 ≤ s) (hs : s ≤ b - a) :
    s * max (b - x) 0 - s ^ 2 / 2 ≤ charge a b x := by
  unfold charge
  rcases le_total (b - x) 0 with hb | hb
  · rw [max_eq_right hb, max_eq_right (by linarith)]
    nlinarith [sq_nonneg s]
  · rcases le_total (a - x) 0 with ha | ha
    · rw [max_eq_left hb, max_eq_right ha]
      nlinarith [sq_nonneg (b - x - s)]
    · rw [max_eq_left hb, max_eq_left ha]
      nlinarith [mul_nonneg (sub_nonneg.2 hs) ha, sq_nonneg (b - a - s)]

theorem abs_sub_eq (x q : ℝ) : |x - q| = 2 * max (q - x) 0 + (x - q) := by
  rcases le_total (q - x) 0 with h | h
  · rw [max_eq_right h, abs_of_nonneg (by linarith)]
    ring
  · rw [max_eq_left h, abs_of_nonpos (by linarith)]
    ring

/-- **Zero charge forces agreement.**  Finitely many occasions with weights; his
probabilities have weighted mean `b`; the baseline is `a < b`.  If the total charge is zero
then `X i = b` on every occasion of positive weight. -/
theorem honesty_of_zero_charge {ι : Type*} (s : Finset ι) (w X : ι → ℝ) {a b : ℝ}
    (hab : a < b) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hmean : ∑ i ∈ s, w i * X i = b * ∑ i ∈ s, w i)
    (hzero : ∑ i ∈ s, w i * charge a b (X i) = 0) :
    ∀ i ∈ s, 0 < w i → X i = b := by
  have hterm : ∀ i ∈ s, 0 ≤ w i * charge a b (X i) :=
    fun i hi => mul_nonneg (hw i hi) (charge_nonneg _ hab.le)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 hzero
  have hge : ∀ i ∈ s, 0 < w i → b ≤ X i := by
    intro i hi hpos
    rcases mul_eq_zero.1 (hz i hi) with h | h
    · exact absurd h hpos.ne'
    · exact (charge_eq_zero_iff _ hab).1 h
  have hterm2 : ∀ i ∈ s, 0 ≤ w i * (X i - b) := by
    intro i hi
    rcases (hw i hi).eq_or_lt with h0 | hpos
    · rw [← h0]
      simp
    · exact mul_nonneg hpos.le (sub_nonneg.2 (hge i hi hpos))
  have hsum2 : ∑ i ∈ s, w i * (X i - b) = 0 := by
    have e : ∑ i ∈ s, w i * (X i - b) = ∑ i ∈ s, w i * X i - b * ∑ i ∈ s, w i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, hmean]
    ring
  have hz2 := (Finset.sum_eq_zero_iff_of_nonneg hterm2).1 hsum2
  intro i hi hpos
  rcases mul_eq_zero.1 (hz2 i hi) with h | h
  · exact absurd h hpos.ne'
  · linarith

/-- **The finite-sample inequality.**  Per-occasion baselines `r i` and prices `q i` with
`q i - r i ≥ Δ`; total charge at most `α` times the total weight; `0 < σ ≤ Δ`. -/
theorem honesty_bound_general {ι : Type*} (s : Finset ι) (w r q X : ι → ℝ) {Δ σ α : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hdir : ∀ i ∈ s, Δ ≤ q i - r i) (hσ0 : 0 < σ) (hσ : σ ≤ Δ)
    (hα : ∑ i ∈ s, w i * charge (r i) (q i) (X i) ≤ α * ∑ i ∈ s, w i) :
    ∑ i ∈ s, w i * |X i - q i| ≤
      2 * (α / σ + σ / 2) * ∑ i ∈ s, w i + |∑ i ∈ s, w i * (X i - q i)| := by
  have key : σ * ∑ i ∈ s, w i * max (q i - X i) 0 ≤ (α + σ ^ 2 / 2) * ∑ i ∈ s, w i := by
    have h1 : ∑ i ∈ s, w i * (σ * max (q i - X i) 0 - σ ^ 2 / 2) ≤
        ∑ i ∈ s, w i * charge (r i) (q i) (X i) :=
      Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left
          (tangent_le_charge (X i) hσ0.le (hσ.trans (hdir i hi))) (hw i hi)
    have h2 : ∑ i ∈ s, w i * (σ * max (q i - X i) 0 - σ ^ 2 / 2) =
        σ * ∑ i ∈ s, w i * max (q i - X i) 0 - σ ^ 2 / 2 * ∑ i ∈ s, w i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hsplit : ∑ i ∈ s, w i * |X i - q i| =
      2 * ∑ i ∈ s, w i * max (q i - X i) 0 + ∑ i ∈ s, w i * (X i - q i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [abs_sub_eq]; ring
  have hU : ∑ i ∈ s, w i * max (q i - X i) 0 ≤ (α / σ + σ / 2) * ∑ i ∈ s, w i := by
    have e : σ * ((α / σ + σ / 2) * ∑ i ∈ s, w i) = (α + σ ^ 2 / 2) * ∑ i ∈ s, w i := by
      field_simp
    exact le_of_mul_le_mul_left (by rw [e]; exact key) hσ0
  have habs := le_abs_self (∑ i ∈ s, w i * (X i - q i))
  rw [hsplit]
  linarith

/-- **The bound, one baseline and one price.**  His probabilities have weighted mean `b`,
the baseline is `a`, the mean charge is at most `α`, and `0 < σ ≤ b - a`. -/
theorem honesty_bound {ι : Type*} (s : Finset ι) (w X : ι → ℝ) {a b σ α : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hσ0 : 0 < σ) (hσ : σ ≤ b - a)
    (hmean : ∑ i ∈ s, w i * X i = b * ∑ i ∈ s, w i)
    (hα : ∑ i ∈ s, w i * charge a b (X i) ≤ α * ∑ i ∈ s, w i) :
    ∑ i ∈ s, w i * |X i - b| ≤ 2 * (α / σ + σ / 2) * ∑ i ∈ s, w i := by
  have h := honesty_bound_general s w (fun _ => a) (fun _ => b) X hw
    (fun _ _ => le_rfl) hσ0 hσ hα
  have hsum2 : ∑ i ∈ s, w i * (X i - b) = 0 := by
    have e : ∑ i ∈ s, w i * (X i - b) = ∑ i ∈ s, w i * X i - b * ∑ i ∈ s, w i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, hmean]
    ring
  rw [hsum2, abs_zero, add_zero] at h
  exact h

/-- **The square-root case**: for `0 < α` and `2α ≤ (b - a)²`, the weighted mean of
`|X - b|` is at most `2 √(2α)`. -/
theorem honesty_bound_sqrt {ι : Type*} (s : Finset ι) (w X : ι → ℝ) {a b α : ℝ}
    (hab : a ≤ b) (hw : ∀ i ∈ s, 0 ≤ w i) (hα0 : 0 < α) (hsmall : 2 * α ≤ (b - a) ^ 2)
    (hmean : ∑ i ∈ s, w i * X i = b * ∑ i ∈ s, w i)
    (hα : ∑ i ∈ s, w i * charge a b (X i) ≤ α * ∑ i ∈ s, w i) :
    ∑ i ∈ s, w i * |X i - b| ≤ 2 * Real.sqrt (2 * α) * ∑ i ∈ s, w i := by
  have h2α : (0 : ℝ) ≤ 2 * α := by linarith
  have hpos : 0 < Real.sqrt (2 * α) := Real.sqrt_pos.2 (by linarith)
  have hsq : Real.sqrt (2 * α) ^ 2 = 2 * α := Real.sq_sqrt h2α
  have hle : Real.sqrt (2 * α) ≤ b - a := by
    by_contra hcon
    rw [not_le] at hcon
    have hba : 0 ≤ b - a := by linarith
    nlinarith
  have h := honesty_bound s w X hw hpos hle hmean hα
  have e : α / Real.sqrt (2 * α) + Real.sqrt (2 * α) / 2 = Real.sqrt (2 * α) := by
    have hd : α / Real.sqrt (2 * α) = Real.sqrt (2 * α) / 2 := by
      rw [div_eq_iff hpos.ne']
      nlinarith
    linarith
  rw [e] at h
  exact h

/-- **The other case**, at `σ = b - a`: the weighted mean of `|X - b|` is at most
`2α/(b - a) + (b - a)`. -/
theorem honesty_bound_large {ι : Type*} (s : Finset ι) (w X : ι → ℝ) {a b α : ℝ}
    (hab : a < b) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hmean : ∑ i ∈ s, w i * X i = b * ∑ i ∈ s, w i)
    (hα : ∑ i ∈ s, w i * charge a b (X i) ≤ α * ∑ i ∈ s, w i) :
    ∑ i ∈ s, w i * |X i - b| ≤ (2 * α / (b - a) + (b - a)) * ∑ i ∈ s, w i := by
  have h := honesty_bound s w X hw (sub_pos.2 hab) le_rfl hmean hα
  have e : 2 * (α / (b - a) + (b - a) / 2) = 2 * α / (b - a) + (b - a) := by ring
  rw [e] at h
  exact h

/-! ## Witnesses -/

namespace Witness

/-- One occasion, weight `1`, his probability `1/2`, the baseline `0`, her price `1/2`. -/
def X₀ : Fin 1 → ℝ := fun _ => 1 / 2

theorem charge_at_half : charge 0 (1 / 2) (1 / 2) = 0 :=
  (charge_eq_zero_iff (1 / 2) (by norm_num)).2 le_rfl

/-- The hypotheses of `honesty_of_zero_charge` are satisfiable. -/
theorem zero_charge_hypotheses :
    (0 : ℝ) < 1 / 2 ∧ (∀ i ∈ (univ : Finset (Fin 1)), (0 : ℝ) ≤ (fun _ => (1 : ℝ)) i) ∧
      ∑ i ∈ (univ : Finset (Fin 1)), (fun _ => (1 : ℝ)) i * X₀ i =
        1 / 2 * ∑ i ∈ (univ : Finset (Fin 1)), (fun _ => (1 : ℝ)) i ∧
      ∑ i ∈ (univ : Finset (Fin 1)), (fun _ => (1 : ℝ)) i * charge 0 (1 / 2) (X₀ i) = 0 := by
  refine ⟨by norm_num, fun _ _ => by norm_num, ?_, ?_⟩
  · simp [X₀]
  · simp only [X₀, charge_at_half, mul_zero, Finset.sum_const_zero]

/-- The conclusion on the witness. -/
theorem zero_charge_conclusion : ∀ i ∈ (univ : Finset (Fin 1)),
    (0 : ℝ) < (fun _ => (1 : ℝ)) i → X₀ i = 1 / 2 :=
  honesty_of_zero_charge univ (fun _ => 1) X₀ zero_charge_hypotheses.1
    zero_charge_hypotheses.2.1 zero_charge_hypotheses.2.2.1 zero_charge_hypotheses.2.2.2

/-- Two occasions of weight `1`: his probability is `0` on one and `1` on the other. -/
def X₁ : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1

theorem charge_at_zero : charge 0 (1 / 2) 0 = 1 / 8 := by
  unfold charge
  rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2 - 0), max_eq_left (by norm_num : (0 : ℝ) ≤ 0 - 0)]
  norm_num

theorem charge_at_one : charge 0 (1 / 2) 1 = 0 :=
  (charge_eq_zero_iff 1 (by norm_num)).2 (by norm_num)

/-- The hypotheses of `honesty_bound` are satisfiable with a positive charge: mean charge
`1/16`, `σ = 1/2 = b - a`. -/
theorem bound_hypotheses :
    (∀ i ∈ (univ : Finset (Fin 2)), (0 : ℝ) ≤ (fun _ => (1 : ℝ)) i) ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 / 2 - 0 ∧
      ∑ i ∈ (univ : Finset (Fin 2)), (fun _ => (1 : ℝ)) i * X₁ i =
        1 / 2 * ∑ i ∈ (univ : Finset (Fin 2)), (fun _ => (1 : ℝ)) i ∧
      ∑ i ∈ (univ : Finset (Fin 2)), (fun _ => (1 : ℝ)) i * charge 0 (1 / 2) (X₁ i) ≤
        1 / 16 * ∑ i ∈ (univ : Finset (Fin 2)), (fun _ => (1 : ℝ)) i := by
  refine ⟨fun _ _ => by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · simp [X₁, Fin.sum_univ_two]
  · have h0 : X₁ 0 = 0 := by simp [X₁]
    have h1 : X₁ 1 = 1 := by simp [X₁]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, h0, h1, charge_at_zero, charge_at_one]
    norm_num

/-- The mean distance on the witness is `1/2`, within the bound. -/
theorem bound_conclusion :
    ∑ i ∈ (univ : Finset (Fin 2)), (fun _ => (1 : ℝ)) i * |X₁ i - 1 / 2| ≤
      2 * ((1 / 16 : ℝ) / (1 / 2) + (1 / 2) / 2) *
        ∑ i ∈ (univ : Finset (Fin 2)), (fun _ => (1 : ℝ)) i :=
  honesty_bound univ (fun _ => 1) X₁ bound_hypotheses.1 bound_hypotheses.2.1
    bound_hypotheses.2.2.1 bound_hypotheses.2.2.2.1 bound_hypotheses.2.2.2.2

end Witness

end

end Workspace.Deference.Contrib.HonestyFromNonManipulation

#print axioms Workspace.Deference.Contrib.HonestyFromNonManipulation.charge
#print axioms Workspace.Deference.Contrib.HonestyFromNonManipulation.integral_sub_const
#print axioms Workspace.Deference.Contrib.HonestyFromNonManipulation.integral_pos_part_of_le
#print axioms Workspace.Deference.Contrib.HonestyFromNonManipulation.integral_pos_part_of_ge
#print axioms Workspace.Deference.Contrib.HonestyFromNonManipulation.charge_eq_integral
#print axioms Workspace.Deference.Contrib.HonestyFromNonManipulation.charge_nonneg
#print axioms Workspace.Deference.Contrib.HonestyFromNonManipulation.charge_eq_zero_iff
#print axioms Workspace.Deference.Contrib.HonestyFromNonManipulation.tangent_le_charge
#print axioms Workspace.Deference.Contrib.HonestyFromNonManipulation.abs_sub_eq
#print axioms Workspace.Deference.Contrib.HonestyFromNonManipulation.honesty_of_zero_charge
#print axioms Workspace.Deference.Contrib.HonestyFromNonManipulation.honesty_bound_general
#print axioms Workspace.Deference.Contrib.HonestyFromNonManipulation.honesty_bound
#print axioms Workspace.Deference.Contrib.HonestyFromNonManipulation.honesty_bound_sqrt
#print axioms Workspace.Deference.Contrib.HonestyFromNonManipulation.honesty_bound_large
#print axioms Workspace.Deference.Contrib.HonestyFromNonManipulation.Witness.X₀
#print axioms Workspace.Deference.Contrib.HonestyFromNonManipulation.Witness.charge_at_half
#print axioms Workspace.Deference.Contrib.HonestyFromNonManipulation.Witness.zero_charge_hypotheses
#print axioms Workspace.Deference.Contrib.HonestyFromNonManipulation.Witness.zero_charge_conclusion
#print axioms Workspace.Deference.Contrib.HonestyFromNonManipulation.Witness.X₁
#print axioms Workspace.Deference.Contrib.HonestyFromNonManipulation.Witness.charge_at_zero
#print axioms Workspace.Deference.Contrib.HonestyFromNonManipulation.Witness.charge_at_one
#print axioms Workspace.Deference.Contrib.HonestyFromNonManipulation.Witness.bound_hypotheses
#print axioms Workspace.Deference.Contrib.HonestyFromNonManipulation.Witness.bound_conclusion
