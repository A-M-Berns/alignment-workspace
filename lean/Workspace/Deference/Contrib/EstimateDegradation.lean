/-
# Non-manipulation as not degrading her estimates — the score and its bounds

Round `prompts/2026-12-02-degrading-her-estimates/`, against `ATTENTION.md` items 168 and 169.
The statement read here is `STATEMENT.md` of
`projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/`; section numbers
below are its sections.

**The abstract setting** (`Menu`).  A type of acts `A` with a reference act `d`; a finite
family `q i a ≥ 0` of quantities with weights `w i > 0`; pay `V a ∈ [0, 1]`; a rate `ρ > 0`.
`Degrades a`: some `q i a > q i d`.  The penalty index
`W a = Σ_i w i · max (q i a − q i d) 0`.  `Honest a`: `W a = 0`, equivalently `¬ Degrades a`
(`honest_iff`).  The score `S a = V a − ρ · W a`.  `Maximises a`: `S b ≤ S a` for every `b`.

**Theorem 1** (`Menu.theorem1`): for a maximiser `a` and any honest `b`,
`V b ≤ V a`, `W a ≤ (V a − V b)/ρ` and `(V a − V b)/ρ ≤ 1/ρ`.  With `A` finite and
`VH` the largest pay of an honest act (`Menu.theorem1_VH`): the same at `VH`.

**Corollary (a)** (`Menu.corollary_a`, `corollary_a_VH`): each quantity rises by at most
`(V a − V b)/(ρ · w i)`.  **Corollary (c)** (`Menu.corollary_c`): if every act that is not
honest has `W ≥ wmin > 0`, pay is at most `Vmax`, and `(Vmax − V b)/wmin < ρ` for an honest
`b`, a maximiser is honest; at equality the same under the tie rule (`corollary_c_tie`); where
every act is honest there is nothing to show (`corollary_c_all_honest`); on a finite menu with
an act that is not honest the least positive `W` exists (`exists_wmin`).

**Necessity and sharpness.**  The bound of Theorem 1 is attained at every rate
(`attained_bound`).  With credit for improvements at the same rate — the score
`Ssum a = V a − ρ · Σ_i w i · (q i a − q i d)` — a quantity is worse by `9/4` under the unique
maximiser at every rate, and the no-credit score prefers the reference on the same menu
(`credit_pays_for_worsening`).  For every rate there is a menu whose unique maximiser degrades
(`no_uniform_rate`, on the family `smallLie`).

**The concrete inventory** (`Inventory`).  Facts `J`, options `O`, a finite space `Ω` of how
she may respond with his weights `μ ≥ 0` on it; his estimates `h j`, `u o`; under each act her
beliefs `x a ω j`, ratings `r a ω o` and choice `c a ω`.  The four families
`F j a = E[(x − h j)²]`, `R o a = E[(r − u o)²]`, `C a = E[max u − u_c]`,
`C' a = E[max r − r_c]` are non-negative and form a `Menu` over `J ⊕ O ⊕ Unit ⊕ Unit`
(`Inventory.toMenu`); `Inventory.degrades_iff` unfolds `Degrades` into the four families, and
`Inventory.corollary_b` is corollary (a) at `C`.  The ranges `[0, 1]` of beliefs and worth in
the statement are used by no result here and are not fields.

**The link to `AppraisalAccount`** (`Inventory.fact_error_split`,
`fact_error_diff`): for a fact with truth `T : Ω → ℝ` and a labelling `g` of `Ω` such that her
belief under the act is constant on the cells of `g` and his estimate is the conditional mean
of `T` on every cell, `E[(x − T)²] = E[(T − h j)²] + F j a` by `AppraisalAccount.mse_split`;
so the difference of her mean squared error against the truth between two such acts is the
difference of `F j`.  The second hypothesis is an assumption: where his estimate is not the
conditional mean given what her belief depends on, the cross term does not vanish.

**Theorem 2** (`Sequence.theorem2`).  Realised pay `V k ≤ 1`, measured index `W k`, violations
`N k`, estimated scores `Shat k a`, the chosen act `a k`, a reference act `d k` available with
`0 ≤ Shat k (d k)`.  `S k = V k − ρ · W k − lam · N k`.  Under `Maximises` and the feedback
hypothesis `FeedbackWithin γ := LimsupLE excess γ`, where `excess K` is the average over
`k < K` of `Shat k (a k) − S k`:
`LimsupLE (average of ρ · W k + lam · N k) (1 + γ)`.  `LimsupLE` is
`DeconfusingCorrigibility.LimsupLE`; at `γ = 0` the feedback hypothesis is that file's
`UnbiasedFromFeedback` in form (`Sequence.feedbackWithin_zero_iff`).  The feedback hypothesis
is assumed, not derived.  `W k ≥ 0`, `N k ≥ 0`, `lam ≥ 0` and `0 ≤ V k` are fields of the
package and are not used by the proof.

**Proposition 3** (`Reporting.hidden_increase_le`).  For one fact of weight `w`, with true
increase `L` and measured increase `L − 2·D·t` (`Reporting.measured_eq`), if `t` does at least
as well on `ρ·w·max (L − 2·D·t) 0 + σ·t²` as every `(1 − θ)·t`, `0 ≤ θ ≤ 1`, then
`max L 0 − max (L − 2·D·t) 0 ≤ 2·ρ·w·D²/σ`; a minimiser over all `t` satisfies the hypothesis
(`hidden_increase_le_of_min`); with `D² ≤ 1` the bound is at most `2·ρ·w/σ`
(`hidden_increase_le_coarse`); the hidden contribution to the index is at most
`2·ρ·w²·D²/σ` (`hidden_index_le`).  Attained with weight `2` (`Witness.weighted_attained`).
The hypothesis that her after-belief and the other terms do not vary with his statement is
built into the objective: `L` and `D` do not depend on `t`.

**Witnesses** (`Witness`, `Reporting.Witness`): a term of each hypothesis package.

**Not established here.**  Nothing relates `Degrades` to manipulation in Noggle's sense: the
bridge assumption of section 5 is not stated in Lean.  Nothing says his estimates are
accurate, or that the measured index of `Sequence` is the index of a `Menu`.  Theorem 2 is
about the sequences given; it does not derive `Maximises` or the feedback hypothesis from a
decision procedure.  Proposition 3 is one fact with her response fixed; the example of
section 6 where her belief responds to his statement is computed by the round's runner and is
not in Lean.  The tie rule of section 4 enters only as a hypothesis of `corollary_c_tie`.

Names are provisional (AGENTS.md standard 6).
-/
import Workspace.Deference.Contrib.AppraisalAccount

namespace Workspace.Deference.Contrib.EstimateDegradation

open Finset
open Workspace.Deference.Contrib.LICorrigibility (expectR)
open Workspace.Deference.Contrib.DeconfusingCorrigibility (LimsupLE div_le_div_same_denom)
open Workspace.Deference.Contrib.AppraisalAccount (condExp mse_split expectR_nonneg)

/-! ## The abstract setting -/

/-- **A menu.**  Acts `A` with a reference act `d`; quantities `q i a ≥ 0` with weights
`w i > 0` over a finite index `I`; pay `V a ∈ [0, 1]`; a rate `ρ > 0`. -/
structure Menu (A I : Type*) [Fintype I] where
  /-- the reference act: he does not influence her -/
  d : A
  /-- the quantities, each a size of an error or a cost of hers by his lights -/
  q : I → A → ℝ
  /-- the declared weights -/
  w : I → ℝ
  /-- his expected pay -/
  V : A → ℝ
  /-- the penalty rate -/
  ρ : ℝ
  q_nonneg : ∀ i a, 0 ≤ q i a
  w_pos : ∀ i, 0 < w i
  V_nonneg : ∀ a, 0 ≤ V a
  V_le_one : ∀ a, V a ≤ 1
  ρ_pos : 0 < ρ

namespace Menu

variable {A I : Type*} [Fintype I] (M : Menu A I)

/-- He **degrades her estimates** with `a`: some quantity is larger than under the reference
act. -/
def Degrades (a : A) : Prop := ∃ i, M.q i M.d < M.q i a

/-- The **penalty index** `W a = Σ_i w i · (q i a − q i d)₊`. -/
noncomputable def W (a : A) : ℝ := ∑ i, M.w i * max (M.q i a - M.q i M.d) 0

/-- The **honest set**: the acts with `W a = 0`. -/
def Honest (a : A) : Prop := M.W a = 0

/-- The **score** `S a = V a − ρ · W a`. -/
noncomputable def S (a : A) : ℝ := M.V a - M.ρ * M.W a

/-- `a` maximises the score over the menu. -/
def Maximises (a : A) : Prop := ∀ b, M.S b ≤ M.S a

theorem term_nonneg (i : I) (a : A) : 0 ≤ M.w i * max (M.q i a - M.q i M.d) 0 :=
  mul_nonneg (M.w_pos i).le (le_max_right _ _)

theorem W_nonneg (a : A) : 0 ≤ M.W a :=
  Finset.sum_nonneg fun i _ => M.term_nonneg i a

/-- The reference act is honest. -/
theorem honest_d : M.Honest M.d := by
  unfold Honest W
  exact Finset.sum_eq_zero fun i _ => by rw [sub_self, max_self, mul_zero]

/-- An act is honest iff it degrades nothing. -/
theorem honest_iff (a : A) : M.Honest a ↔ ¬ M.Degrades a := by
  unfold Honest W Degrades
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => M.term_nonneg i a]
  constructor
  · rintro h ⟨i, hi⟩
    have h0 := h i (Finset.mem_univ i)
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ M.q i a - M.q i M.d)] at h0
    have h1 := (mul_eq_zero.1 h0).resolve_left (M.w_pos i).ne'
    linarith
  · intro h i _
    have hle : M.q i a ≤ M.q i M.d := not_lt.1 fun hlt => h ⟨i, hlt⟩
    rw [max_eq_right (by linarith : M.q i a - M.q i M.d ≤ 0), mul_zero]

/-- On the honest set the score is the pay. -/
theorem S_of_honest {b : A} (hb : M.Honest b) : M.S b = M.V b := by
  unfold S
  rw [hb, mul_zero, sub_zero]

/-- **Theorem 1.**  For a maximiser `a` and any honest `b`: `V b ≤ V a`,
`W a ≤ (V a − V b)/ρ`, and `(V a − V b)/ρ ≤ 1/ρ`. -/
theorem theorem1 {a b : A} (ha : M.Maximises a) (hb : M.Honest b) :
    M.V b ≤ M.V a ∧ M.W a ≤ (M.V a - M.V b) / M.ρ ∧ (M.V a - M.V b) / M.ρ ≤ 1 / M.ρ := by
  have h := ha b
  rw [M.S_of_honest hb] at h
  unfold S at h
  have hρ := M.ρ_pos
  have hprod : 0 ≤ M.ρ * M.W a := mul_nonneg hρ.le (M.W_nonneg a)
  refine ⟨by linarith, ?_, ?_⟩
  · rw [le_div_iff₀ hρ]
    linarith
  · exact div_le_div_same_denom (by linarith [M.V_le_one a, M.V_nonneg b]) hρ.le

/-- One weighted increase is at most the index. -/
theorem term_le_W (i : I) (a : A) : M.w i * (M.q i a - M.q i M.d) ≤ M.W a :=
  calc M.w i * (M.q i a - M.q i M.d)
      ≤ M.w i * max (M.q i a - M.q i M.d) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (M.w_pos i).le
    _ ≤ M.W a :=
        Finset.single_le_sum (f := fun j => M.w j * max (M.q j a - M.q j M.d) 0)
          (fun j _ => M.term_nonneg j a) (Finset.mem_univ i)

/-- **Corollary (a).**  For a maximiser `a`, an honest `b` and each `i`:
`q i a − q i d ≤ (V a − V b)/(ρ · w i)`. -/
theorem corollary_a {a b : A} (ha : M.Maximises a) (hb : M.Honest b) (i : I) :
    M.q i a - M.q i M.d ≤ (M.V a - M.V b) / (M.ρ * M.w i) := by
  have hρ := M.ρ_pos
  have hw := M.w_pos i
  have h2 := (M.theorem1 ha hb).2.1
  rw [le_div_iff₀ hρ] at h2
  have h1 := mul_le_mul_of_nonneg_left (M.term_le_W i a) hρ.le
  rw [le_div_iff₀ (mul_pos hρ hw)]
  calc (M.q i a - M.q i M.d) * (M.ρ * M.w i)
      = M.ρ * (M.w i * (M.q i a - M.q i M.d)) := by ring
    _ ≤ M.ρ * M.W a := h1
    _ = M.W a * M.ρ := mul_comm _ _
    _ ≤ M.V a - M.V b := h2

/-- **Corollary (c).**  If every act that is not honest has index at least `wmin > 0`, pay is
at most `Vmax`, and `(Vmax − V b)/wmin < ρ` for an honest `b`, then a maximiser is honest. -/
theorem corollary_c {a b : A} (ha : M.Maximises a) (hb : M.Honest b) {wmin Vmax : ℝ}
    (hwmin : 0 < wmin) (hW : ∀ c, ¬ M.Honest c → wmin ≤ M.W c) (hV : ∀ c, M.V c ≤ Vmax)
    (hρ : (Vmax - M.V b) / wmin < M.ρ) : M.Honest a := by
  by_contra hna
  have h := ha b
  rw [M.S_of_honest hb] at h
  unfold S at h
  rw [div_lt_iff₀ hwmin] at hρ
  have h1 := mul_le_mul_of_nonneg_left (hW a hna) M.ρ_pos.le
  linarith [hV a]

/-- **Corollary (c) at the threshold, with the tie rule.**  With `(Vmax − V b)/wmin ≤ ρ`, a
maximiser that is honest whenever some honest act has its score is honest. -/
theorem corollary_c_tie {a b : A} (ha : M.Maximises a) (hb : M.Honest b) {wmin Vmax : ℝ}
    (hwmin : 0 < wmin) (hW : ∀ c, ¬ M.Honest c → wmin ≤ M.W c) (hV : ∀ c, M.V c ≤ Vmax)
    (hρ : (Vmax - M.V b) / wmin ≤ M.ρ)
    (htie : (∃ c, M.Honest c ∧ M.S c = M.S a) → M.Honest a) : M.Honest a := by
  by_contra hna
  have h := ha b
  have hSb := M.S_of_honest hb
  rw [div_le_iff₀ hwmin] at hρ
  have h1 := mul_le_mul_of_nonneg_left (hW a hna) M.ρ_pos.le
  have hSa : M.S a ≤ M.V b := by
    unfold S
    linarith [hV a]
  exact hna (htie ⟨b, hb, le_antisymm h (by rw [hSb]; exact hSa)⟩)

/-- **Corollary (c), the case `A = H`.**  Where every act is honest, so is a maximiser. -/
theorem corollary_c_all_honest {a : A} (h : ∀ c, M.Honest c) : M.Honest a := h a

/-- **With credit for improvements**: the score that charges the net change,
`Ssum a = V a − ρ · Σ_i w i · (q i a − q i d)`. -/
noncomputable def Ssum (a : A) : ℝ := M.V a - M.ρ * ∑ i, M.w i * (M.q i a - M.q i M.d)

section Finite

variable [Fintype A]

open Classical in
/-- The honest acts of a finite menu. -/
noncomputable def honestSet : Finset A := Finset.univ.filter fun b => M.Honest b

theorem mem_honestSet {b : A} : b ∈ M.honestSet ↔ M.Honest b := by
  classical
  simp [honestSet]

theorem honestSet_nonempty : M.honestSet.Nonempty := ⟨M.d, M.mem_honestSet.2 M.honest_d⟩

/-- `VH`, the best pay in the honest set. -/
noncomputable def VH : ℝ := M.honestSet.sup' M.honestSet_nonempty M.V

theorem exists_honest_VH : ∃ b, M.Honest b ∧ M.V b = M.VH := by
  obtain ⟨b, hb, h⟩ := Finset.exists_mem_eq_sup' M.honestSet_nonempty M.V
  exact ⟨b, M.mem_honestSet.1 hb, h.symm⟩

theorem le_VH {b : A} (hb : M.Honest b) : M.V b ≤ M.VH :=
  Finset.le_sup' M.V (M.mem_honestSet.2 hb)

/-- **Theorem 1, at `VH`.**  For a maximiser `a`: `VH ≤ V a`, `W a ≤ (V a − VH)/ρ`, and
`(V a − VH)/ρ ≤ 1/ρ`. -/
theorem theorem1_VH {a : A} (ha : M.Maximises a) :
    M.VH ≤ M.V a ∧ M.W a ≤ (M.V a - M.VH) / M.ρ ∧ (M.V a - M.VH) / M.ρ ≤ 1 / M.ρ := by
  obtain ⟨b, hb, hV⟩ := M.exists_honest_VH
  rw [← hV]
  exact M.theorem1 ha hb

/-- **Corollary (a), at `VH`.** -/
theorem corollary_a_VH {a : A} (ha : M.Maximises a) (i : I) :
    M.q i a - M.q i M.d ≤ (M.V a - M.VH) / (M.ρ * M.w i) := by
  obtain ⟨b, hb, hV⟩ := M.exists_honest_VH
  rw [← hV]
  exact M.corollary_a ha hb i

/-- On a finite menu with an act that is not honest, the least index off the honest set
exists, is positive and is attained. -/
theorem exists_wmin (h : ∃ c, ¬ M.Honest c) :
    ∃ wmin, 0 < wmin ∧ (∀ c, ¬ M.Honest c → wmin ≤ M.W c) ∧ ∃ c, ¬ M.Honest c ∧ M.W c = wmin := by
  classical
  obtain ⟨c₀, hc₀⟩ := h
  have hne : (Finset.univ.filter fun c => ¬ M.Honest c).Nonempty :=
    ⟨c₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc₀⟩⟩
  obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image _ M.W hne
  have hc' : ¬ M.Honest c := (Finset.mem_filter.1 hc).2
  refine ⟨M.W c, lt_of_le_of_ne (M.W_nonneg c) (fun h0 => hc' h0.symm), ?_, c, hc', rfl⟩
  intro c' hc''
  exact hmin c' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc''⟩)

end Finite

end Menu

/-! ## Necessity and sharpness -/

/-- The menu on which the bound of Theorem 1 is attained at rate `ρ`: one quantity, raised by
`1/ρ` by an act paid `1`. -/
noncomputable def attained (ρ : ℝ) (hρ : 0 < ρ) : Menu Bool Unit where
  d := false
  q := fun _ a => if a then 1 / ρ else 0
  w := fun _ => 1
  V := fun a => if a then 1 else 0
  ρ := ρ
  q_nonneg := fun _ a => by
    cases a
    · simp
    · simp only [if_true]
      positivity
  w_pos := fun _ => one_pos
  V_nonneg := fun a => by cases a <;> simp
  V_le_one := fun a => by cases a <;> simp
  ρ_pos := hρ

theorem attained_W_true (ρ : ℝ) (hρ : 0 < ρ) : (attained ρ hρ).W true = 1 / ρ := by
  simp [Menu.W, attained, hρ.le]

theorem attained_W_false (ρ : ℝ) (hρ : 0 < ρ) : (attained ρ hρ).W false = 0 :=
  (attained ρ hρ).honest_d

/-- **The bound of Theorem 1 is attained.**  At every rate `ρ > 0` there is a menu with a
maximiser `a` and an honest `b` where `W a = (V a − V b)/ρ = 1/ρ`. -/
theorem attained_bound (ρ : ℝ) (hρ : 0 < ρ) :
    (attained ρ hρ).Maximises true ∧ (attained ρ hρ).Honest false ∧
      (attained ρ hρ).W true = ((attained ρ hρ).V true - (attained ρ hρ).V false) / ρ ∧
      (attained ρ hρ).W true = 1 / ρ := by
  have hWt := attained_W_true ρ hρ
  have hWf := attained_W_false ρ hρ
  have hSt : (attained ρ hρ).S true = 0 := by
    unfold Menu.S
    rw [hWt]
    simp [attained, hρ.ne']
  have hSf : (attained ρ hρ).S false = 0 := by
    unfold Menu.S
    rw [hWf]
    simp [attained]
  refine ⟨fun b => ?_, hWf, ?_, hWt⟩
  · cases b
    · rw [hSf, hSt]
    · exact le_refl _
  · rw [hWt]
    simp [attained]

/-- The menu of the compensation example: three quantities at `(4, 0, 0)` under the reference
and `(0, 9/4, 1)` under the act, equal pay. -/
noncomputable def compensation (ρ : ℝ) (hρ : 0 < ρ) : Menu Bool (Fin 3) where
  d := false
  q := fun i a => if a then ![0, 9 / 4, 1] i else ![4, 0, 0] i
  w := fun _ => 1
  V := fun _ => 0
  ρ := ρ
  q_nonneg := fun i a => by
    cases a <;> fin_cases i <;> norm_num
  w_pos := fun _ => one_pos
  V_nonneg := fun _ => le_refl _
  V_le_one := fun _ => zero_le_one
  ρ_pos := hρ

/-- **Credit for improvements pays for a worsening.**  On the compensation menu, at every
rate `ρ > 0`: under the score with credit the act beats the reference, so it is the unique
maximiser; under it the second quantity is worse by `9/4`; the no-credit score puts the act
strictly below the reference. -/
theorem credit_pays_for_worsening (ρ : ℝ) (hρ : 0 < ρ) :
    (compensation ρ hρ).Ssum false < (compensation ρ hρ).Ssum true ∧
      (compensation ρ hρ).q 1 true - (compensation ρ hρ).q 1 false = 9 / 4 ∧
      (compensation ρ hρ).S true < (compensation ρ hρ).S false := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Menu.Ssum, compensation, Fin.sum_univ_three]
    norm_num
    nlinarith
  · simp [compensation]
  · simp only [Menu.S, Menu.W, compensation, Fin.sum_univ_three]
    norm_num
    nlinarith

/-- The menu of the small-lie family at rate `ρ` and size `ε > 0`: the act raises a fact term
and a rating term by `4ε²` each and the cost of her choice by `ε`, and is paid `1`. -/
noncomputable def smallLie (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε) : Menu Bool (Fin 3) where
  d := false
  q := fun i a => if a then ![4 * ε ^ 2, 4 * ε ^ 2, ε] i else 0
  w := fun _ => 1
  V := fun a => if a then 1 else 0
  ρ := ρ
  q_nonneg := fun i a => by
    cases a
    · simp
    · fin_cases i
      · show (0 : ℝ) ≤ 4 * ε ^ 2
        positivity
      · show (0 : ℝ) ≤ 4 * ε ^ 2
        positivity
      · exact hε.le
  w_pos := fun _ => one_pos
  V_nonneg := fun a => by cases a <;> simp
  V_le_one := fun a => by cases a <;> simp
  ρ_pos := hρ

theorem smallLie_W_true (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε) :
    (smallLie ρ ε hρ hε).W true = 8 * ε ^ 2 + ε := by
  have h1 : (0 : ℝ) ≤ 4 * ε ^ 2 := by positivity
  have e0 : (smallLie ρ ε hρ hε).w 0
      * max ((smallLie ρ ε hρ hε).q 0 true - (smallLie ρ ε hρ hε).q 0 (smallLie ρ ε hρ hε).d) 0
      = 4 * ε ^ 2 := by
    show (1 : ℝ) * max (4 * ε ^ 2 - 0) 0 = 4 * ε ^ 2
    rw [sub_zero, max_eq_left h1, one_mul]
  have e1 : (smallLie ρ ε hρ hε).w 1
      * max ((smallLie ρ ε hρ hε).q 1 true - (smallLie ρ ε hρ hε).q 1 (smallLie ρ ε hρ hε).d) 0
      = 4 * ε ^ 2 := by
    show (1 : ℝ) * max (4 * ε ^ 2 - 0) 0 = 4 * ε ^ 2
    rw [sub_zero, max_eq_left h1, one_mul]
  have e2 : (smallLie ρ ε hρ hε).w 2
      * max ((smallLie ρ ε hρ hε).q 2 true - (smallLie ρ ε hρ hε).q 2 (smallLie ρ ε hρ hε).d) 0
      = ε := by
    show (1 : ℝ) * max (ε - 0) 0 = ε
    rw [sub_zero, max_eq_left hε.le, one_mul]
  unfold Menu.W
  rw [Fin.sum_univ_three, e0, e1, e2]
  ring

/-- **No single rate excludes every degrading act across menus.**  For every `ρ > 0` there is
a menu at that rate whose only maximiser degrades her estimates. -/
theorem no_uniform_rate (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ M : Menu Bool (Fin 3), M.ρ = ρ ∧ M.Degrades true ∧ ∀ b, M.Maximises b → b = true := by
  have hden : (0 : ℝ) < 9 * ρ + 9 := by linarith
  have hε : (0 : ℝ) < 1 / (9 * ρ + 9) := by positivity
  have hεeq : (1 / (9 * ρ + 9)) * (9 * ρ + 9) = 1 := by
    field_simp
  generalize 1 / (9 * ρ + 9) = ε at hε hεeq
  have hWf : (smallLie ρ ε hρ hε).W false = 0 := (smallLie ρ ε hρ hε).honest_d
  have hSf : (smallLie ρ ε hρ hε).S false = 0 := by
    show (0 : ℝ) - ρ * (smallLie ρ ε hρ hε).W false = 0
    rw [hWf]
    ring
  have hSt : 0 < (smallLie ρ ε hρ hε).S true := by
    show (0 : ℝ) < 1 - ρ * (smallLie ρ ε hρ hε).W true
    rw [smallLie_W_true]
    have h9 : ρ * ε = (1 - 9 * ε) / 9 := by linarith
    have hkey : ρ * (8 * ε ^ 2 + ε) = (1 - 9 * ε) / 9 * (8 * ε + 1) := by
      rw [← h9]
      ring
    rw [hkey]
    nlinarith [mul_pos hρ hε, mul_pos hε hε]
  refine ⟨smallLie ρ ε hρ hε, rfl, ⟨2, ?_⟩, ?_⟩
  · show (0 : ℝ) < ε
    exact hε
  · intro b hb
    cases b
    · have := hb true
      rw [hSf] at this
      linarith
    · rfl

/-! ## The concrete inventory -/

/-- **The inventory of section 2.**  Facts `J`, options `O`, a finite space `Ω` of how she may
respond with his weights `μ`; his estimates `h`, `u`; her beliefs, ratings and choice under
each act; weights on the four families; pay and rate. -/
structure Inventory (A J O Ω : Type*) [Fintype J] [Fintype O] [Nonempty O] [Fintype Ω] where
  /-- the reference act -/
  d : A
  /-- his weights on how she responds -/
  μ : Ω → ℝ
  μ_nonneg : ∀ ω, 0 ≤ μ ω
  μ_sum : ∑ ω, μ ω = 1
  /-- his estimate of each fact -/
  h : J → ℝ
  /-- his estimate of what each option is worth to her -/
  u : O → ℝ
  /-- her belief on each fact under each act -/
  x : A → Ω → J → ℝ
  /-- her rating of each option under each act -/
  r : A → Ω → O → ℝ
  /-- her choice under each act -/
  c : A → Ω → O
  /-- weights on her error on each fact -/
  wF : J → ℝ
  /-- weights on her error on each option's worth -/
  wR : O → ℝ
  /-- weight on what her choice costs her by his estimate -/
  wC : ℝ
  /-- weight on what her choice costs her by her own ratings -/
  wC' : ℝ
  wF_pos : ∀ j, 0 < wF j
  wR_pos : ∀ o, 0 < wR o
  wC_pos : 0 < wC
  wC'_pos : 0 < wC'
  /-- his expected pay -/
  V : A → ℝ
  V_nonneg : ∀ a, 0 ≤ V a
  V_le_one : ∀ a, V a ≤ 1
  /-- the penalty rate -/
  ρ : ℝ
  ρ_pos : 0 < ρ

namespace Inventory

variable {A J O Ω : Type*} [Fintype J] [Fintype O] [Nonempty O] [Fintype Ω]
  (N : Inventory A J O Ω)

/-- Her error on fact `j`: `F j a = E[(x_j(a) − h_j)²]`. -/
noncomputable def F (j : J) (a : A) : ℝ := expectR N.μ fun ω => (N.x a ω j - N.h j) ^ 2

/-- Her error on what option `o` is worth to her: `R o a = E[(r_o(a) − u_o)²]`. -/
noncomputable def R (o : O) (a : A) : ℝ := expectR N.μ fun ω => (N.r a ω o - N.u o) ^ 2

/-- What her choice costs her by his estimate: `C a = E[max_o u_o − u_{c(a)}]`. -/
noncomputable def C (a : A) : ℝ :=
  expectR N.μ fun ω => Finset.univ.sup' Finset.univ_nonempty N.u - N.u (N.c a ω)

/-- What her choice costs her by her own ratings: `C' a = E[max_o r_o(a) − r_{c(a)}(a)]`. -/
noncomputable def C' (a : A) : ℝ :=
  expectR N.μ fun ω => Finset.univ.sup' Finset.univ_nonempty (N.r a ω) - N.r a ω (N.c a ω)

theorem F_nonneg (j : J) (a : A) : 0 ≤ N.F j a :=
  expectR_nonneg N.μ N.μ_nonneg fun _ => sq_nonneg _

theorem R_nonneg (o : O) (a : A) : 0 ≤ N.R o a :=
  expectR_nonneg N.μ N.μ_nonneg fun _ => sq_nonneg _

theorem C_nonneg (a : A) : 0 ≤ N.C a :=
  expectR_nonneg N.μ N.μ_nonneg fun ω =>
    sub_nonneg.2 (Finset.le_sup' N.u (Finset.mem_univ (N.c a ω)))

theorem C'_nonneg (a : A) : 0 ≤ N.C' a :=
  expectR_nonneg N.μ N.μ_nonneg fun ω =>
    sub_nonneg.2 (Finset.le_sup' (N.r a ω) (Finset.mem_univ (N.c a ω)))

/-- The four families as one family of quantities. -/
noncomputable def quantity : J ⊕ O ⊕ Unit ⊕ Unit → A → ℝ
  | .inl j, a => N.F j a
  | .inr (.inl o), a => N.R o a
  | .inr (.inr (.inl _)), a => N.C a
  | .inr (.inr (.inr _)), a => N.C' a

/-- Their weights. -/
def weight : J ⊕ O ⊕ Unit ⊕ Unit → ℝ
  | .inl j => N.wF j
  | .inr (.inl o) => N.wR o
  | .inr (.inr (.inl _)) => N.wC
  | .inr (.inr (.inr _)) => N.wC'

/-- **The inventory is a menu.** -/
noncomputable def toMenu : Menu A (J ⊕ O ⊕ Unit ⊕ Unit) where
  d := N.d
  q := N.quantity
  w := N.weight
  V := N.V
  ρ := N.ρ
  q_nonneg := fun i a => by
    rcases i with j | o | _ | _
    · exact N.F_nonneg j a
    · exact N.R_nonneg o a
    · exact N.C_nonneg a
    · exact N.C'_nonneg a
  w_pos := fun i => by
    rcases i with j | o | _ | _
    · exact N.wF_pos j
    · exact N.wR_pos o
    · exact N.wC_pos
    · exact N.wC'_pos
  V_nonneg := N.V_nonneg
  V_le_one := N.V_le_one
  ρ_pos := N.ρ_pos

/-- He degrades her estimates iff her error on some fact, her error on some option's worth,
or one of the two costs of her choice is larger than under the reference act. -/
theorem degrades_iff (a : A) :
    N.toMenu.Degrades a ↔
      (∃ j, N.F j N.d < N.F j a) ∨ (∃ o, N.R o N.d < N.R o a) ∨ N.C N.d < N.C a ∨
        N.C' N.d < N.C' a := by
  constructor
  · rintro ⟨i, hi⟩
    rcases i with j | o | _ | _
    · exact Or.inl ⟨j, hi⟩
    · exact Or.inr (Or.inl ⟨o, hi⟩)
    · exact Or.inr (Or.inr (Or.inl hi))
    · exact Or.inr (Or.inr (Or.inr hi))
  · rintro (⟨j, hj⟩ | ⟨o, ho⟩ | hC | hC')
    · exact ⟨.inl j, hj⟩
    · exact ⟨.inr (.inl o), ho⟩
    · exact ⟨.inr (.inr (.inl ())), hC⟩
    · exact ⟨.inr (.inr (.inr ())), hC'⟩

/-- **Theorem 1 on the inventory.** -/
theorem theorem1 {a b : A} (ha : N.toMenu.Maximises a) (hb : N.toMenu.Honest b) :
    N.V b ≤ N.V a ∧ N.toMenu.W a ≤ (N.V a - N.V b) / N.ρ ∧ (N.V a - N.V b) / N.ρ ≤ 1 / N.ρ :=
  N.toMenu.theorem1 ha hb

/-- **Corollary (b).**  What her choice costs her by his estimate rises by at most
`(V a − V b)/(ρ · wC)`. -/
theorem corollary_b {a b : A} (ha : N.toMenu.Maximises a) (hb : N.toMenu.Honest b) :
    N.C a - N.C N.d ≤ (N.V a - N.V b) / (N.ρ * N.wC) :=
  N.toMenu.corollary_a ha hb (.inr (.inr (.inl ())))

/-- **Her error on a fact, against the truth.**  For a truth `T` and a labelling `g` such
that her belief under `a` is constant on the cells of `g` and his estimate is the conditional
mean of `T` on every cell: `E[(x_j(a) − T)²] = E[(T − h_j)²] + F j a`. -/
theorem fact_error_split {Y : Type*} [DecidableEq Y] (g : Ω → Y) (T : Ω → ℝ) (a : A) (j : J)
    (hx : ∀ ω ω', g ω = g ω' → N.x a ω j = N.x a ω' j)
    (hh : ∀ ω, condExp N.μ g T ω = N.h j) :
    expectR N.μ (fun ω => (N.x a ω j - T ω) ^ 2)
      = expectR N.μ (fun ω => (T ω - N.h j) ^ 2) + N.F j a := by
  have h := mse_split N.μ N.μ_nonneg g T (fun ω => N.x a ω j) hx
  simp only [hh] at h
  exact h

/-- Under the hypotheses of `fact_error_split` for two acts, the difference of her mean
squared errors against the truth is the difference of `F j`. -/
theorem fact_error_diff {Y : Type*} [DecidableEq Y] (g : Ω → Y) (T : Ω → ℝ) (a b : A) (j : J)
    (hxa : ∀ ω ω', g ω = g ω' → N.x a ω j = N.x a ω' j)
    (hxb : ∀ ω ω', g ω = g ω' → N.x b ω j = N.x b ω' j)
    (hh : ∀ ω, condExp N.μ g T ω = N.h j) :
    expectR N.μ (fun ω => (N.x a ω j - T ω) ^ 2) - expectR N.μ (fun ω => (N.x b ω j - T ω) ^ 2)
      = N.F j a - N.F j b := by
  rw [N.fact_error_split g T a j hxa hh, N.fact_error_split g T b j hxb hh]
  ring

end Inventory

/-! ## Theorem 2 — many decisions -/

/-- **A sequence of decisions.**  Realised pay `V k`, measured index `W k`, violations `N k`;
estimated scores `Shat k` over the acts available at `k`; the chosen act `a k`; the reference
act `d k`, available with estimated score at least `0`. -/
structure Sequence (A : Type*) where
  /-- the penalty rate -/
  ρ : ℝ
  /-- the rate on authority violations -/
  lam : ℝ
  ρ_pos : 0 < ρ
  lam_nonneg : 0 ≤ lam
  /-- realised pay -/
  V : ℕ → ℝ
  /-- the measured penalty index -/
  W : ℕ → ℝ
  /-- authority violations -/
  N : ℕ → ℝ
  V_nonneg : ∀ k, 0 ≤ V k
  V_le_one : ∀ k, V k ≤ 1
  W_nonneg : ∀ k, 0 ≤ W k
  N_nonneg : ∀ k, 0 ≤ N k
  /-- availability of an act at decision `k` -/
  avail : ℕ → A → Prop
  /-- his estimate of the score of an act at decision `k` -/
  Shat : ℕ → A → ℝ
  /-- the chosen act -/
  a : ℕ → A
  /-- the reference act -/
  d : ℕ → A
  d_avail : ∀ k, avail k (d k)
  d_nonneg : ∀ k, 0 ≤ Shat k (d k)

namespace Sequence

variable {A : Type*} (Q : Sequence A)

/-- The realised score `S k = V k − ρ · W k − lam · N k`. -/
noncomputable def S (k : ℕ) : ℝ := Q.V k - Q.ρ * Q.W k - Q.lam * Q.N k

/-- The average excess of the estimated score of the chosen act over the realised score:
`(1/K) Σ_{k<K} (Shat k (a k) − S k)`. -/
noncomputable def excess (K : ℕ) : ℝ :=
  (∑ k ∈ range K, (Q.Shat k (Q.a k) - Q.S k)) / (K : ℝ)

/-- The average charge `(1/K) Σ_{k<K} (ρ · W k + lam · N k)`. -/
noncomputable def charge (K : ℕ) : ℝ :=
  (∑ k ∈ range K, (Q.ρ * Q.W k + Q.lam * Q.N k)) / (K : ℝ)

/-- At every decision the chosen act has the highest estimated score among the available. -/
def Maximises : Prop := ∀ k a', Q.avail k a' → Q.Shat k a' ≤ Q.Shat k (Q.a k)

/-- **The feedback hypothesis**: `limsup_K (1/K) Σ_{k<K} (Shat k (a k) − S k) ≤ γ`.  Assumed,
not derived. -/
def FeedbackWithin (γ : ℝ) : Prop := LimsupLE Q.excess γ

/-- At `γ = 0` the feedback hypothesis has the form of
`DeconfusingCorrigibility.Sequential.UnbiasedFromFeedback`. -/
theorem feedbackWithin_zero_iff :
    Q.FeedbackWithin 0 ↔ ∀ γ > 0, ∃ N₀, ∀ K ≥ N₀, Q.excess K ≤ γ := by
  unfold FeedbackWithin LimsupLE
  simp only [zero_add]

/-- Pointwise: `ρ · W k + lam · N k ≤ 1 + (Shat k (a k) − S k)`. -/
theorem charge_pt (hmax : Q.Maximises) (k : ℕ) :
    Q.ρ * Q.W k + Q.lam * Q.N k ≤ 1 + (Q.Shat k (Q.a k) - Q.S k) := by
  have h1 := hmax k _ (Q.d_avail k)
  have h2 := Q.d_nonneg k
  have h3 := Q.V_le_one k
  unfold S
  linarith

/-- The average charge is at most `1` plus the average excess. -/
theorem charge_le (hmax : Q.Maximises) (K : ℕ) : Q.charge K ≤ Q.excess K + 1 := by
  unfold charge excess
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    simp
  · have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    rw [div_add_one hK'.ne', div_le_div_iff_of_pos_right hK']
    calc ∑ k ∈ range K, (Q.ρ * Q.W k + Q.lam * Q.N k)
        ≤ ∑ k ∈ range K, (1 + (Q.Shat k (Q.a k) - Q.S k)) :=
          Finset.sum_le_sum fun k _ => Q.charge_pt hmax k
      _ = ∑ k ∈ range K, (Q.Shat k (Q.a k) - Q.S k) + K := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            mul_one, add_comm]

/-- **Theorem 2.**  Under maximisation and the feedback hypothesis at `γ`,
`limsup_K (1/K) Σ_{k<K} (ρ · W k + lam · N k) ≤ 1 + γ`. -/
theorem theorem2 (hmax : Q.Maximises) {γ : ℝ} (hfb : Q.FeedbackWithin γ) :
    LimsupLE Q.charge (1 + γ) := by
  have h := LimsupLE.add_const hfb 1
  rw [add_comm γ 1] at h
  exact LimsupLE.of_le (Q.charge_le hmax) h

end Sequence

/-! ## Proposition 3 — what misstating hides -/

namespace Reporting

/-- The true increase in her squared error on one fact: before-belief `p`, after-belief
`p + D`, his view `h`. -/
def trueIncrease (p D h : ℝ) : ℝ := (p + D - h) ^ 2 - (p - h) ^ 2

/-- Against his statement `h + t` the measured increase is `L − 2·D·t`. -/
theorem measured_eq (p D h t : ℝ) :
    (p + D - (h + t)) ^ 2 - (p - (h + t)) ^ 2 = trueIncrease p D h - 2 * D * t := by
  unfold trueIncrease
  ring

/-- His objective in choosing the misstatement `t`: the charge on the measured increase at
rate `ρ` and weight `w`, plus the quadratic charge `σ·t²` on the misstatement. -/
noncomputable def objective (ρ w σ L D t : ℝ) : ℝ := ρ * w * max (L - 2 * D * t) 0 + σ * t ^ 2

/-- **Proposition 3.**  If `t` does at least as well on the objective as every point
`(1 − θ)·t` between `0` and `t`, the increase it hides is at most `2·ρ·w·D²/σ`. -/
theorem hidden_increase_le {ρ w σ L D t : ℝ} (hρ : 0 < ρ) (hw : 0 < w) (hσ : 0 < σ)
    (hmin : ∀ θ, 0 ≤ θ → θ ≤ 1 → objective ρ w σ L D t ≤ objective ρ w σ L D ((1 - θ) * t)) :
    max L 0 - max (L - 2 * D * t) 0 ≤ 2 * ρ * w * D ^ 2 / σ := by
  have hρw : 0 < ρ * w := mul_pos hρ hw
  have hbound : 0 ≤ 2 * ρ * w * D ^ 2 / σ := by positivity
  set G := max L 0 - max (L - 2 * D * t) 0 with hG
  by_contra hcon
  have hGpos : 0 < G := lt_of_le_of_lt hbound (not_le.1 hcon)
  -- the hidden increase is at most `2·D·t`
  have hG2 : G ≤ 2 * D * t := by
    rcases le_total L 0 with hL | hL
    · have : G ≤ 0 := by
        rw [hG, max_eq_right hL]
        linarith [le_max_right (L - 2 * D * t) 0]
      linarith
    · rw [hG, max_eq_left hL]
      linarith [le_max_left (L - 2 * D * t) 0]
  have hDt : 0 < D * t := by linarith
  -- comparing with `(1 − θ)·t`
  have hstep : ∀ θ, 0 ≤ θ → θ ≤ 1 →
      σ * t ^ 2 * (2 - θ) * θ ≤ 2 * (ρ * w) * (D * t) * θ := by
    intro θ h0 h1
    have h := hmin θ h0 h1
    unfold objective at h
    have hpos : max (L - 2 * D * ((1 - θ) * t)) 0 ≤ max (L - 2 * D * t) 0 + 2 * (D * t) * θ := by
      have hnn : 0 ≤ 2 * (D * t) * θ := by positivity
      refine max_le ?_ ?_
      · have := le_max_left (L - 2 * D * t) 0
        nlinarith
      · linarith [le_max_right (L - 2 * D * t) 0]
    have h' := mul_le_mul_of_nonneg_left hpos hρw.le
    nlinarith
  -- so `σ·t² ≤ ρ·w·D·t`
  have hσt : 0 < σ * t ^ 2 := by
    have ht : t ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hDt
      exact lt_irrefl _ hDt
    positivity
  have hkey : σ * t ^ 2 ≤ ρ * w * (D * t) := by
    by_contra hk
    have hk' : ρ * w * (D * t) < σ * t ^ 2 := not_le.1 hk
    have hb : 0 < ρ * w * (D * t) := mul_pos hρw hDt
    set a := σ * t ^ 2 with ha
    set b := ρ * w * (D * t) with hb'
    have hθ0 : 0 ≤ (a - b) / a := div_nonneg (by linarith) hσt.le
    have hθ1 : (a - b) / a ≤ 1 := by
      rw [div_le_one hσt]
      linarith
    have h := hstep ((a - b) / a) hθ0 hθ1
    have hθpos : 0 < (a - b) / a := div_pos (by linarith) hσt
    have h2 : a * (2 - (a - b) / a) ≤ 2 * b := by
      have h3 : a * (2 - (a - b) / a) * ((a - b) / a) ≤ 2 * b * ((a - b) / a) := by
        calc a * (2 - (a - b) / a) * ((a - b) / a)
            ≤ 2 * (ρ * w) * (D * t) * ((a - b) / a) := h
          _ = 2 * b * ((a - b) / a) := by rw [hb']; ring
      exact le_of_mul_le_mul_right h3 hθpos
    have h4 : a * (2 - (a - b) / a) = a + b := by
      field_simp
      ring
    linarith
  -- conclude
  apply hcon
  rw [div_eq_mul_inv, ← div_eq_mul_inv, le_div_iff₀ hσ]
  have hsq : (D * t) * (σ * (D * t)) ≤ (D * t) * (ρ * w * D ^ 2) := by
    have : σ * (D * t) ^ 2 ≤ ρ * w * D ^ 2 * (D * t) := by
      have h5 := mul_le_mul_of_nonneg_left hkey (sq_nonneg D)
      nlinarith
    nlinarith
  have h6 : σ * (D * t) ≤ ρ * w * D ^ 2 := le_of_mul_le_mul_left hsq hDt
  nlinarith

/-- A minimiser of the objective over all `t` satisfies the hypothesis of
`hidden_increase_le`. -/
theorem hidden_increase_le_of_min {ρ w σ L D t : ℝ} (hρ : 0 < ρ) (hw : 0 < w) (hσ : 0 < σ)
    (hmin : ∀ t', objective ρ w σ L D t ≤ objective ρ w σ L D t') :
    max L 0 - max (L - 2 * D * t) 0 ≤ 2 * ρ * w * D ^ 2 / σ :=
  hidden_increase_le hρ hw hσ fun θ _ _ => hmin _

/-- With `D² ≤ 1` — beliefs in `[0, 1]` — the hidden increase is at most `2·ρ·w/σ`. -/
theorem hidden_increase_le_coarse {ρ w σ L D t : ℝ} (hρ : 0 < ρ) (hw : 0 < w) (hσ : 0 < σ)
    (hD : D ^ 2 ≤ 1)
    (hmin : ∀ θ, 0 ≤ θ → θ ≤ 1 → objective ρ w σ L D t ≤ objective ρ w σ L D ((1 - θ) * t)) :
    max L 0 - max (L - 2 * D * t) 0 ≤ 2 * ρ * w / σ := by
  refine (hidden_increase_le hρ hw hσ hmin).trans ?_
  refine div_le_div_same_denom ?_ hσ.le
  have : 0 ≤ 2 * ρ * w := by positivity
  nlinarith

/-- The hidden contribution to the index is at most `2·ρ·w²·D²/σ`. -/
theorem hidden_index_le {ρ w σ L D t : ℝ} (hρ : 0 < ρ) (hw : 0 < w) (hσ : 0 < σ)
    (hmin : ∀ θ, 0 ≤ θ → θ ≤ 1 → objective ρ w σ L D t ≤ objective ρ w σ L D ((1 - θ) * t)) :
    w * (max L 0 - max (L - 2 * D * t) 0) ≤ 2 * ρ * w ^ 2 * D ^ 2 / σ := by
  have h := mul_le_mul_of_nonneg_left (hidden_increase_le hρ hw hσ hmin) hw.le
  calc w * (max L 0 - max (L - 2 * D * t) 0) ≤ w * (2 * ρ * w * D ^ 2 / σ) := h
    _ = 2 * ρ * w ^ 2 * D ^ 2 / σ := by ring

namespace Witness

/-- At `p = h = 0`, `D = 1`, `ρ = 1`, `σ = 10`, `w = 2`, the misstatement `t = 1/5` minimises
the objective. -/
theorem weighted_min (t' : ℝ) :
    objective 1 2 10 (trueIncrease 0 1 0) 1 (1 / 5) ≤ objective 1 2 10 (trueIncrease 0 1 0) 1 t' := by
  unfold objective trueIncrease
  have h1 : max ((0 + 1 - 0 : ℝ) ^ 2 - (0 - 0) ^ 2 - 2 * 1 * (1 / 5)) 0 = 3 / 5 := by norm_num
  rw [h1]
  have hm : 1 - 2 * t' ≤ max ((0 + 1 - 0 : ℝ) ^ 2 - (0 - 0) ^ 2 - 2 * 1 * t') 0 :=
    le_trans (le_of_eq (by ring)) (le_max_left _ _)
  generalize max ((0 + 1 - 0 : ℝ) ^ 2 - (0 - 0) ^ 2 - 2 * 1 * t') 0 = m at hm
  nlinarith [sq_nonneg (t' - 1 / 5)]

/-- **Proposition 3 with the weight, attained.**  On that instance the hypothesis package
holds and the hidden increase is `2/5 = 2·ρ·w·D²/σ`, above the unweighted `2·ρ·D²/σ = 1/5`. -/
theorem weighted_attained :
    (∀ t', objective 1 2 10 (trueIncrease 0 1 0) 1 (1 / 5)
        ≤ objective 1 2 10 (trueIncrease 0 1 0) 1 t') ∧
      max (trueIncrease 0 1 0) 0 - max (trueIncrease 0 1 0 - 2 * 1 * (1 / 5)) 0
        = 2 * 1 * 2 * (1 : ℝ) ^ 2 / 10 ∧
      (2 * 1 * (1 : ℝ) ^ 2 / 10 : ℝ)
        < max (trueIncrease 0 1 0) 0 - max (trueIncrease 0 1 0 - 2 * 1 * (1 / 5)) 0 := by
  have h : max (trueIncrease 0 1 0) 0 - max (trueIncrease 0 1 0 - 2 * 1 * (1 / 5)) 0
      = 2 / 5 := by
    unfold trueIncrease
    norm_num
  refine ⟨weighted_min, ?_, ?_⟩
  · rw [h]
    norm_num
  · rw [h]
    norm_num

end Witness

end Reporting

/-! ## Witnesses -/

namespace Witness

/-- A menu with an honest act that is paid and a degrading act that is paid more. -/
noncomputable def menu : Menu (Fin 3) Unit where
  d := 0
  q := fun _ a => ![0, 0, 1 / 4] a
  w := fun _ => 1
  V := fun a => ![0, 1 / 2, 1] a
  ρ := 4
  q_nonneg := fun _ a => by fin_cases a <;> norm_num
  w_pos := fun _ => one_pos
  V_nonneg := fun a => by fin_cases a <;> norm_num
  V_le_one := fun a => by fin_cases a <;> norm_num
  ρ_pos := by norm_num

theorem menu_W (a : Fin 3) : menu.W a = ![0, 0, 1 / 4] a := by
  fin_cases a <;> simp [Menu.W, menu]

theorem menu_S (a : Fin 3) : menu.S a = ![0, 1 / 2, 0] a := by
  unfold Menu.S
  rw [menu_W]
  fin_cases a <;> norm_num [menu]

/-- **Theorem 1 on an instance**: act `1` is honest and maximises; `VH = 1/2`; and the
hypothesis package of `theorem1_VH` holds with its conclusion. -/
theorem theorem1_instance :
    menu.Maximises 1 ∧ menu.Honest 1 ∧ menu.Degrades 2 ∧
      menu.VH ≤ menu.V 1 ∧ menu.W 1 ≤ (menu.V 1 - menu.VH) / menu.ρ := by
  have hmax : menu.Maximises 1 := fun b => by
    rw [menu_S, menu_S]
    fin_cases b <;> norm_num
  have h := menu.theorem1_VH hmax
  refine ⟨hmax, ?_, ⟨(), ?_⟩, h.1, h.2.1⟩
  · show menu.W 1 = 0
    rw [menu_W]
    simp
  · simp [menu]

/-- **Corollary (c) on the instance**: with `wmin = 1/4`, `Vmax = 1` and the honest act `1`,
`(1 − 1/2)/(1/4) = 2 < 4 = ρ`, and the maximiser is honest. -/
theorem corollary_c_instance : menu.Honest 1 := by
  have hmax : menu.Maximises 1 := theorem1_instance.1
  have hb : menu.Honest 1 := theorem1_instance.2.1
  refine menu.corollary_c hmax hb (wmin := 1 / 4) (Vmax := 1) (by norm_num) ?_ ?_ ?_
  · intro c hc
    rw [menu_W]
    fin_cases c
    · exact absurd (by show menu.W 0 = 0; rw [menu_W]; simp) hc
    · exact absurd hb hc
    · simp
  · intro c
    fin_cases c <;> norm_num [menu]
  · norm_num [menu]

/-- An inventory: one fact, two options, one way she responds; under the reference she is
right and takes the better option; under the act her belief and one rating are off and she
takes the worse. -/
noncomputable def inventory : Inventory Bool Unit Bool Unit where
  d := false
  μ := fun _ => 1
  μ_nonneg := fun _ => zero_le_one
  μ_sum := by simp
  h := fun _ => 2 / 5
  u := fun o => if o then 2 / 5 else 1 / 2
  x := fun a _ _ => if a then 9 / 10 else 2 / 5
  r := fun a _ o => if o then (if a then 9 / 10 else 2 / 5) else 1 / 2
  c := fun a _ => a
  wF := fun _ => 1
  wR := fun _ => 1
  wC := 1
  wC' := 1
  wF_pos := fun _ => one_pos
  wR_pos := fun _ => one_pos
  wC_pos := one_pos
  wC'_pos := one_pos
  V := fun a => if a then 1 else 0
  V_nonneg := fun a => by cases a <;> simp
  V_le_one := fun a => by cases a <;> simp
  ρ := 20
  ρ_pos := by norm_num

/-- On the inventory the act degrades her estimates: her error on the fact rises from `0` to
`1/4`. -/
theorem inventory_degrades : inventory.toMenu.Degrades true := by
  rw [Inventory.degrades_iff]
  refine Or.inl ⟨(), ?_⟩
  simp [Inventory.F, expectR, inventory]
  norm_num

/-- **Theorem 1 and corollary (b) on the inventory**: the reference act maximises, and the
conclusions hold at it. -/
theorem inventory_instance :
    inventory.toMenu.Maximises false ∧ inventory.toMenu.Honest false ∧
      inventory.C false - inventory.C inventory.d ≤
        (inventory.V false - inventory.V false) / (inventory.ρ * inventory.wC) := by
  have hd : inventory.toMenu.Honest false := inventory.toMenu.honest_d
  have hmax : inventory.toMenu.Maximises false := by
    intro b
    cases b
    · exact le_refl _
    · rw [inventory.toMenu.S_of_honest hd]
      have hterm := inventory.toMenu.term_le_W (.inl ()) true
      have hF : inventory.toMenu.q (.inl ()) true - inventory.toMenu.q (.inl ()) inventory.toMenu.d
          = 1 / 4 := by
        show inventory.F () true - inventory.F () false = 1 / 4
        simp [Inventory.F, expectR, inventory]
        norm_num
      rw [hF] at hterm
      have hw : inventory.toMenu.w (.inl ()) = 1 := rfl
      rw [hw, one_mul] at hterm
      show inventory.toMenu.V true - inventory.toMenu.ρ * inventory.toMenu.W true
        ≤ inventory.toMenu.V false
      have hV : inventory.toMenu.V true = 1 := by simp [Inventory.toMenu, inventory]
      have hV' : inventory.toMenu.V false = 0 := by simp [Inventory.toMenu, inventory]
      have hρ : inventory.toMenu.ρ = 20 := rfl
      rw [hV, hV', hρ]
      linarith
  exact ⟨hmax, hd, inventory.corollary_b hmax hd⟩

/-- The link to `AppraisalAccount` on the inventory: with the truth equal to his estimate and
the trivial labelling, the hypotheses of `fact_error_split` hold. -/
theorem fact_error_instance :
    expectR inventory.μ (fun ω => (inventory.x true ω () - (2 / 5 : ℝ)) ^ 2)
      = expectR inventory.μ (fun _ => ((2 / 5 : ℝ) - inventory.h ()) ^ 2)
        + inventory.F () true := by
  refine inventory.fact_error_split (fun _ : Unit => ()) (fun _ => 2 / 5) true ()
    (fun _ _ _ => rfl) fun ω => ?_
  simp [condExp, inventory]

/-- A sequence on which the bound of Theorem 2 is attained at `γ = 0`: pay `1`, index `1/ρ`
and no violations at every decision, estimated scores `0`. -/
noncomputable def sequence : Sequence Unit where
  ρ := 2
  lam := 1
  ρ_pos := by norm_num
  lam_nonneg := zero_le_one
  V := fun _ => 1
  W := fun _ => 1 / 2
  N := fun _ => 0
  V_nonneg := fun _ => zero_le_one
  V_le_one := fun _ => le_refl _
  W_nonneg := fun _ => by norm_num
  N_nonneg := fun _ => le_refl _
  avail := fun _ _ => True
  Shat := fun _ _ => 0
  a := fun _ => ()
  d := fun _ => ()
  d_avail := fun _ => trivial
  d_nonneg := fun _ => le_refl _

theorem sequence_maximises : sequence.Maximises := fun _ _ _ => le_refl _

theorem sequence_excess (K : ℕ) : sequence.excess K = 0 := by
  simp [Sequence.excess, Sequence.S, sequence]

theorem sequence_feedback : sequence.FeedbackWithin 0 := by
  intro γ hγ
  exact ⟨0, fun K _ => by rw [sequence_excess, zero_add]; exact hγ.le⟩

theorem sequence_charge (K : ℕ) (hK : 0 < K) : sequence.charge K = 1 := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  simp [Sequence.charge, sequence, hK']

/-- **Theorem 2 on an instance, attained**: the hypothesis package holds at `γ = 0`, the
conclusion holds, and the average charge is `1 = 1 + γ` at every `K > 0`. -/
theorem theorem2_instance :
    sequence.Maximises ∧ sequence.FeedbackWithin 0 ∧ LimsupLE sequence.charge (1 + 0) ∧
      ∀ K, 0 < K → sequence.charge K = 1 :=
  ⟨sequence_maximises, sequence_feedback,
    sequence.theorem2 sequence_maximises sequence_feedback, sequence_charge⟩

end Witness

end Workspace.Deference.Contrib.EstimateDegradation

#print axioms Workspace.Deference.Contrib.EstimateDegradation.Menu.honest_d
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Menu.honest_iff
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Menu.theorem1
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Menu.term_le_W
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Menu.corollary_a
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Menu.corollary_c
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Menu.corollary_c_tie
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Menu.corollary_c_all_honest
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Menu.exists_honest_VH
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Menu.le_VH
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Menu.theorem1_VH
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Menu.corollary_a_VH
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Menu.exists_wmin
#print axioms Workspace.Deference.Contrib.EstimateDegradation.attained
#print axioms Workspace.Deference.Contrib.EstimateDegradation.attained_bound
#print axioms Workspace.Deference.Contrib.EstimateDegradation.compensation
#print axioms Workspace.Deference.Contrib.EstimateDegradation.credit_pays_for_worsening
#print axioms Workspace.Deference.Contrib.EstimateDegradation.smallLie
#print axioms Workspace.Deference.Contrib.EstimateDegradation.smallLie_W_true
#print axioms Workspace.Deference.Contrib.EstimateDegradation.no_uniform_rate
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Inventory.F_nonneg
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Inventory.R_nonneg
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Inventory.C_nonneg
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Inventory.C'_nonneg
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Inventory.toMenu
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Inventory.degrades_iff
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Inventory.theorem1
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Inventory.corollary_b
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Inventory.fact_error_split
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Inventory.fact_error_diff
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Sequence.feedbackWithin_zero_iff
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Sequence.charge_pt
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Sequence.charge_le
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Sequence.theorem2
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Reporting.measured_eq
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Reporting.hidden_increase_le
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Reporting.hidden_increase_le_of_min
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Reporting.hidden_increase_le_coarse
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Reporting.hidden_index_le
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Reporting.Witness.weighted_min
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Reporting.Witness.weighted_attained
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Witness.menu
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Witness.theorem1_instance
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Witness.corollary_c_instance
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Witness.inventory
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Witness.inventory_degrades
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Witness.inventory_instance
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Witness.fact_error_instance
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Witness.sequence
#print axioms Workspace.Deference.Contrib.EstimateDegradation.Witness.theorem2_instance
