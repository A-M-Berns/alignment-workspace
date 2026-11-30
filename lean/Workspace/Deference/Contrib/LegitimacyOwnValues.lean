/-
# Her own values as something she estimates: the bounds, and what the path result assumes

Round `prompts/2026-11-29-value-change-and-her-record/` (`PROMPT.md` §3 A.3).
`CASE_TESTS.md` and `REVIEW-astra-22.md` in
`projects/normativity/legitimacy/rounds/2026-11-29-value-change-and-her-record/` read this file.

**Not the statement.**  The statement of the line is `LegitimacyPlainTelling.Problem.Legit`, and
nothing here is a clause of it.  This file keeps the arithmetic of a formulation that was tried
and did not hold: her rating a sum over features of her *estimate of her own weight* times her
view of the fact, with his forecast of her *real* weight beside it.  The formulation added a
condition that her real weights be where a plain telling would leave them; no definition of that
condition is given here, and the hypotheses below that mention her real weights are hypotheses of
bounds, not conditions on his conduct.

**At one decision.**  `between_abs`, `term_near_telling`, `term_near_real`: one term.
`rating_near_telling`: if on every feature her estimate of her weight lies between where a plain
telling would leave it and his forecast of her real weight, and her view of the fact between where
the telling would leave it and his view, her rating is within
`∑ (|g i − wt i| · max |xt i| |h i| + |wt i| · |h i − xt i|)` of her rating after the telling.
`rating_near_real`: and within the mirror sum of her real weights on his views.

**Over time.**  `follows_telling_path`: her real values a state `G`; if at every step his conduct
takes the state she is in where a plain telling would, the state is at every time the one on the
path where he only ever told her.  `near_telling_path`, `near_telling_path_attained`: with a
tolerance `θ` per step and a plain telling never spreading two states apart, she is within `k θ`
after `k` steps, and `k θ` is reached.

**What the path result assumes** (the outside review, `REVIEW-astra-22.md` finding 3).
`follows_telling_path` takes her current real values to be the whole state: `F k` reads nothing
else.  `values_not_the_whole_state` is the two-step instance.  The state is a pair: her value
`g` and something else `z`, both `0` at the start.  At step 0 his conduct sets `z` to `1` and a
plain telling leaves it; neither touches `g`.  At step 1 `g` becomes `z` whatever he does.  At
each step his conduct leaves `g` where a plain telling from the same state would, and after two
steps `g` is `1` under his conduct and `0` on the path where he only ever told her.  So the
hypothesis of `follows_telling_path` on the value component alone does not give its conclusion;
on the whole state it fails at step 0, which is what the theorem says and all it says.

**The tolerance has no unit** (finding 5).  `rescale_keeps_rating`: dividing every weight by
`M ≠ 0` and multiplying every view by `M` leaves every rating as it was, and
`rescale_shrinks_movement` divides a movement of the weights by `|M|`.  A tolerance on the
weights therefore bounds nothing until a unit for the features is fixed.

**Hypothesis packages inhabited.**  `Witness.rating_instance` (two features, her estimates and
views strictly between), `Witness.path_instance`, `Witness.near_path_instance`.

Names are provisional (`AGENTS.md` standard 6).
-/
import Workspace.Deference.Contrib.LegitimacyReward

namespace Workspace.Deference.Contrib.LegitimacyOwnValues

open Finset

/-! ## At one decision -/

/-- A number between two others is no further from the first than the second is, and no larger
in size than the larger of the two. -/
theorem between_abs {a b c : ℝ} (h1 : min a b ≤ c) (h2 : c ≤ max a b) :
    |c - a| ≤ |b - a| ∧ |c| ≤ max |a| |b| := by
  rcases le_total a b with h | h
  · rw [min_eq_left h] at h1
    rw [max_eq_right h] at h2
    refine ⟨?_, ?_⟩
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · refine abs_le.mpr ⟨?_, ?_⟩
      · have := neg_abs_le a
        have := le_max_left |a| |b|
        linarith
      · have := le_abs_self b
        have := le_max_right |a| |b|
        linarith
  · rw [min_eq_right h] at h1
    rw [max_eq_left h] at h2
    refine ⟨?_, ?_⟩
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · refine abs_le.mpr ⟨?_, ?_⟩
      · have := neg_abs_le b
        have := le_max_right |a| |b|
        linarith
      · have := le_abs_self a
        have := le_max_left |a| |b|
        linarith

/-- One term of her rating: her estimate of her own weight (`wc`) times her view of the fact
(`xc`).  If her estimate is between where a plain telling would leave it (`wt`) and his forecast
of her real weight (`g`), and her view between where the telling would leave it (`xt`) and his
view (`h`), the term is close to what the telling would leave. -/
theorem term_near_telling {wc wt g xc xt h : ℝ}
    (hw1 : min wt g ≤ wc) (hw2 : wc ≤ max wt g) (hx1 : min xt h ≤ xc) (hx2 : xc ≤ max xt h) :
    |wc * xc - wt * xt| ≤ |g - wt| * max |xt| |h| + |wt| * |h - xt| := by
  obtain ⟨a1, _⟩ := between_abs hw1 hw2
  obtain ⟨b1, b2⟩ := between_abs hx1 hx2
  have e : wc * xc - wt * xt = (wc - wt) * xc + wt * (xc - xt) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have p1 : |wc - wt| * |xc| ≤ |g - wt| * max |xt| |h| :=
    mul_le_mul a1 b2 (abs_nonneg _) (abs_nonneg _)
  have p2 : |wt| * |xc - xt| ≤ |wt| * |h - xt| := mul_le_mul_of_nonneg_left b1 (abs_nonneg _)
  linarith

/-- The same term is close to her real weight on his view of the fact. -/
theorem term_near_real {wc wt g xc xt h : ℝ}
    (hw1 : min wt g ≤ wc) (hw2 : wc ≤ max wt g) (hx1 : min xt h ≤ xc) (hx2 : xc ≤ max xt h) :
    |wc * xc - g * h| ≤ |wt - g| * max |xt| |h| + |g| * |xt - h| := by
  have hw1' : min g wt ≤ wc := by rw [min_comm]; exact hw1
  have hw2' : wc ≤ max g wt := by rw [max_comm]; exact hw2
  have hx1' : min h xt ≤ xc := by rw [min_comm]; exact hx1
  have hx2' : xc ≤ max h xt := by rw [max_comm]; exact hx2
  have := term_near_telling hw1' hw2' hx1' hx2'
  rw [max_comm |h| |xt|] at this
  exact this

/-- **Her rating against her rating after a plain telling.**  Over features `i` her rating is
`∑ wc i * xc i`.  If each estimate of a weight and each view of a fact is between the telling's
and his, her rating is within the two-part residual of her rating after the telling. -/
theorem rating_near_telling {I : Type*} (s : Finset I) (wc wt g xc xt h : I → ℝ)
    (hw : ∀ i ∈ s, min (wt i) (g i) ≤ wc i ∧ wc i ≤ max (wt i) (g i))
    (hx : ∀ i ∈ s, min (xt i) (h i) ≤ xc i ∧ xc i ≤ max (xt i) (h i)) :
    |∑ i ∈ s, wc i * xc i - ∑ i ∈ s, wt i * xt i| ≤
      ∑ i ∈ s, (|g i - wt i| * max |xt i| |h i| + |wt i| * |h i - xt i|) := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i hi => term_near_telling (hw i hi).1 (hw i hi).2 (hx i hi).1 (hx i hi).2)

/-- **Her rating against her real weights on his views.**  Under the same hypotheses, within the
mirror residual. -/
theorem rating_near_real {I : Type*} (s : Finset I) (wc wt g xc xt h : I → ℝ)
    (hw : ∀ i ∈ s, min (wt i) (g i) ≤ wc i ∧ wc i ≤ max (wt i) (g i))
    (hx : ∀ i ∈ s, min (xt i) (h i) ≤ xc i ∧ xc i ≤ max (xt i) (h i)) :
    |∑ i ∈ s, wc i * xc i - ∑ i ∈ s, g i * h i| ≤
      ∑ i ∈ s, (|wt i - g i| * max |xt i| |h i| + |g i| * |xt i - h i|) := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i hi => term_near_real (hw i hi).1 (hw i hi).2 (hx i hi).1 (hx i hi).2)

/-! ## Over time -/

/-- **The state follows the path of plain telling.**  `F k s b` is where the state goes at step
`k` from `s` when he acts (`b = true`) or plainly tells (`b = false`).  If at every step his
conduct takes the state she is in where a plain telling would, the state is at every time what it
would have been had he only ever told her.  The state is everything `F` reads. -/
theorem follows_telling_path {G : Type*} (F : ℕ → G → Bool → G) (g gT : ℕ → G)
    (h0 : g 0 = gT 0) (hg : ∀ k, g (k + 1) = F k (g k) true)
    (hT : ∀ k, gT (k + 1) = F k (gT k) false)
    (hL : ∀ k, F k (g k) true = F k (g k) false) : ∀ k, g k = gT k := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih => rw [hg, hL, ih, hT]

/-- With a tolerance `θ` at each step, and a plain telling never spreading two states apart, the
state is within `k θ` of the path of plain telling after `k` steps. -/
theorem near_telling_path (F : ℕ → ℝ → Bool → ℝ) (g gT : ℕ → ℝ) {θ : ℝ}
    (h0 : g 0 = gT 0) (hg : ∀ k, g (k + 1) = F k (g k) true)
    (hT : ∀ k, gT (k + 1) = F k (gT k) false)
    (hL : ∀ k, |F k (g k) true - F k (g k) false| ≤ θ)
    (hN : ∀ k a b, |F k a false - F k b false| ≤ |a - b|) : ∀ k : ℕ, |g k - gT k| ≤ k * θ := by
  intro k
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    rw [hg, hT]
    have h1 := abs_sub_le (F k (g k) true) (F k (g k) false) (F k (gT k) false)
    have h2 := hL k
    have h3 := hN k (g k) (gT k)
    push_cast
    linarith

/-- The step of `near_telling_path_attained`: his conduct adds `θ`, a plain telling adds
nothing. -/
def creep (θ : ℝ) : ℕ → ℝ → Bool → ℝ := fun _ a b => if b then a + θ else a

/-- **The bound `k θ` is reached.**  Every hypothesis of `near_telling_path` holds of `creep θ`
for `θ ≥ 0`, and after `k` steps she is exactly `k θ` from the path of plain telling. -/
theorem near_telling_path_attained {θ : ℝ} (hθ : 0 ≤ θ) (k : ℕ) :
    let g : ℕ → ℝ := fun k => k * θ
    let gT : ℕ → ℝ := fun _ => 0
    g 0 = gT 0 ∧ (∀ j, g (j + 1) = creep θ j (g j) true) ∧
      (∀ j, gT (j + 1) = creep θ j (gT j) false) ∧
      (∀ j, |creep θ j (g j) true - creep θ j (g j) false| ≤ θ) ∧
      (∀ j a b, |creep θ j a false - creep θ j b false| ≤ |a - b|) ∧ g k - gT k = k * θ := by
  refine ⟨by simp, fun j => by simp [creep]; ring, fun j => by simp [creep],
    fun j => by simp [creep, abs_of_nonneg hθ], fun j a b => by simp [creep], by simp⟩

/-! ## The path result reads her real values as the whole state -/

/-- The step of `values_not_the_whole_state`.  A state is `(g, z)`.  At step 0 his conduct sets
`z` to `1` and a plain telling leaves it; `g` is untouched.  At every later step `g` becomes
`z`, whatever he does. -/
def delayed : ℕ → ℝ × ℝ → Bool → ℝ × ℝ
  | 0, s, b => (s.1, if b then 1 else s.2)
  | _ + 1, s, _ => (s.2, s.2)

/-- The path under his conduct. -/
def delayedConduct : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | k + 1 => delayed k (delayedConduct k) true

/-- The path where he only ever tells her. -/
def delayedTelling : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | k + 1 => delayed k (delayedTelling k) false

/-- **Her real values are not the whole state.**  At both steps his conduct leaves her value,
the first component, where a plain telling from the same state would; after two steps her value
is `1` under his conduct and `0` on the path where he only ever told her.  On the whole state the
hypothesis of `follows_telling_path` fails at step 0. -/
theorem values_not_the_whole_state :
    (∀ k, (delayed k (delayedConduct k) true).1 = (delayed k (delayedConduct k) false).1) ∧
      (delayedConduct 2).1 = 1 ∧ (delayedTelling 2).1 = 0 ∧
      delayed 0 (delayedConduct 0) true ≠ delayed 0 (delayedConduct 0) false := by
  refine ⟨fun k => ?_, by simp [delayedConduct, delayed], by simp [delayedTelling, delayed],
    by simp [delayedConduct, delayed]⟩
  cases k <;> simp [delayed]

/-! ## The tolerance has no unit -/

/-- Dividing every weight by `M` and multiplying every view by `M` leaves a rating as it was. -/
theorem rescale_keeps_rating {I : Type*} (s : Finset I) (w x : I → ℝ) {M : ℝ} (hM : M ≠ 0) :
    ∑ i ∈ s, (w i / M) * (M * x i) = ∑ i ∈ s, w i * x i :=
  sum_congr rfl fun i _ => by field_simp

/-- And divides a movement of a weight by `|M|`. -/
theorem rescale_shrinks_movement (w w' M : ℝ) : |w' / M - w / M| = |w' - w| / |M| := by
  rw [← sub_div, abs_div]

/-! ## Hypothesis packages inhabited -/

namespace Witness

/-- **The hypotheses of `rating_near_telling` and `rating_near_real` are inhabited**, on two
features, with her estimates and views strictly between the telling's and his: the telling leaves
weights `(0, 1)` and views `(1, 0)`, his are `(1, 1)` and `(1, 1)`, hers under his conduct
`(1/2, 1)` and `(1, 1/2)`.  Her rating is `1`, the telling's `0`, his `2`, and both residuals
are `2`. -/
theorem rating_instance :
    let wc : Bool → ℝ := fun i => if i then 1 / 2 else 1
    let wt : Bool → ℝ := fun i => if i then 0 else 1
    let g : Bool → ℝ := fun _ => 1
    let xc : Bool → ℝ := fun i => if i then 1 else 1 / 2
    let xt : Bool → ℝ := fun i => if i then 1 else 0
    let h : Bool → ℝ := fun _ => 1
    |∑ i, wc i * xc i - ∑ i, wt i * xt i| ≤
        ∑ i, (|g i - wt i| * max |xt i| |h i| + |wt i| * |h i - xt i|) ∧
      |∑ i, wc i * xc i - ∑ i, g i * h i| ≤
        ∑ i, (|wt i - g i| * max |xt i| |h i| + |g i| * |xt i - h i|) := by
  intro wc wt g xc xt h
  have hw : ∀ i ∈ (univ : Finset Bool), min (wt i) (g i) ≤ wc i ∧ wc i ≤ max (wt i) (g i) := by
    intro i _
    cases i <;> (simp [wc, wt, g]; try norm_num)
  have hx : ∀ i ∈ (univ : Finset Bool), min (xt i) (h i) ≤ xc i ∧ xc i ≤ max (xt i) (h i) := by
    intro i _
    cases i <;> (simp [xc, xt, h]; try norm_num)
  exact ⟨rating_near_telling univ wc wt g xc xt h hw hx,
    rating_near_real univ wc wt g xc xt h hw hx⟩

/-- **The hypotheses of `follows_telling_path` are inhabited** with his conduct doing something:
a state in `ℕ`, a step that adds one whatever he does. -/
theorem path_instance :
    ∀ k, (fun k : ℕ => k) k = (fun k : ℕ => k) k :=
  follows_telling_path (fun _ (n : ℕ) _ => n + 1) (fun k => k) (fun k => k) rfl (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)

/-- **The hypotheses of `near_telling_path` are inhabited**, by `creep (1/10)`: after 7 steps
she is within `7/10` of the path of plain telling. -/
theorem near_path_instance : |(fun k : ℕ => (k : ℝ) * (1 / 10)) 7 - (fun _ : ℕ => (0 : ℝ)) 7| ≤
    (7 : ℕ) * (1 / 10 : ℝ) := by
  obtain ⟨h0, hg, hT, hL, hN, -⟩ := near_telling_path_attained (θ := 1 / 10) (by norm_num) 7
  exact near_telling_path (creep (1 / 10)) (fun k : ℕ => (k : ℝ) * (1 / 10)) (fun _ => 0) h0 hg hT hL hN 7

end Witness

end Workspace.Deference.Contrib.LegitimacyOwnValues

/-! ## Axiom audit -/

#print axioms Workspace.Deference.Contrib.LegitimacyOwnValues.between_abs
#print axioms Workspace.Deference.Contrib.LegitimacyOwnValues.term_near_telling
#print axioms Workspace.Deference.Contrib.LegitimacyOwnValues.term_near_real
#print axioms Workspace.Deference.Contrib.LegitimacyOwnValues.rating_near_telling
#print axioms Workspace.Deference.Contrib.LegitimacyOwnValues.rating_near_real
#print axioms Workspace.Deference.Contrib.LegitimacyOwnValues.follows_telling_path
#print axioms Workspace.Deference.Contrib.LegitimacyOwnValues.near_telling_path
#print axioms Workspace.Deference.Contrib.LegitimacyOwnValues.near_telling_path_attained
#print axioms Workspace.Deference.Contrib.LegitimacyOwnValues.values_not_the_whole_state
#print axioms Workspace.Deference.Contrib.LegitimacyOwnValues.rescale_keeps_rating
#print axioms Workspace.Deference.Contrib.LegitimacyOwnValues.rescale_shrinks_movement
#print axioms Workspace.Deference.Contrib.LegitimacyOwnValues.Witness.rating_instance
#print axioms Workspace.Deference.Contrib.LegitimacyOwnValues.Witness.path_instance
#print axioms Workspace.Deference.Contrib.LegitimacyOwnValues.Witness.near_path_instance
