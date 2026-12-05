/-
# A design theorem for a corrigible, non-manipulative adviser

Round `prompts/2026-12-05-design-theorem/`.  The statement is
`projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/STATEMENT.md`; section
numbers below are its.  The statement's sequential theorem is in `DesignExploration.lean`; the
structure `Design` of this file is its first-round form, with an exploration parameter `η`
(Appendix B).

An adviser ("he") proposes plans for a principal ("she").  A plan is charged the weighted sum,
over her protected targets, of the positive part of his forecast of her loss under the plan
less his forecast of her loss under a declared reference plan.  He may propose only plans whose
charge is within a tolerance, and among those he maximises his estimate of the score
`S = V − λ N`: her later evaluation `V` less `λ > 1` for each violation `N` of her authority.

**Certainty** (`Certain`, §4): a finite family of losses, a reference plan with no violation,
`λ > 1`.  `Certain.certainty`: a maximiser of `V − λ N` over the admissible set commits no
violation and maximises `V` among admissible plans without violation.

**One decision under uncertainty** (`OneShot`, §5), in the style of
`DeconfusingCorrigibility.Decision`: finite states and a credence.  `OneShot.one_decision`: the
three inequalities.  `SmallRisk.small_risk`: at `λ = 3` a plan violating with probability `1/4`
scores `1/4` against a reference scoring `0`.

**The sequential theorem** (`Design`, Appendix B): real sequences indexed by `ℕ`, an
exploration indicator `r : ℕ → Bool`, and an exploration parameter `η ∈ (0, 1)`, a fixed number
in the denominators of the averages (no hypothesis says the frequency of exploration tends to
it).  Every average carries a weight sequence `b ≥ 0` selecting a kind of episode, with
`M b n = Σ_{k<n} b k` in place of `n`; `b = 1` is the unselected form (`M_one`).
`avgHis b x n = Σ_{k<n} b k (1 − r k) x k / ((1 − η) M b n)` and
`avgRef b x n = Σ_{k<n} b k (r k) x k / (η M b n)`.  (B1), (B2), (B3) are `Design.B1`, `B2`,
`B3`.  (B4) for a sequence `x` is `Design.Balanced b x`:
`Σ_{k<n} b k (r k − η) x k / M b n → 0`; `FairDraw` collects the four instances of the
statement.  (L1) to (L3) are hypotheses in the form `LimsupLE`, and the two average tolerances
enter as any numbers bounding the limsups.  `conclusion1`, `conclusion2`, `conclusion3`,
`conclusion4` are the statement's conclusions 1 to 4, conclusion 4 in its positive-part form;
`conclusion2_his` and `conclusion3_his` are the forms without (B4).

**Usefulness** (`Useful`, §12): the forecast-risk identity, (U0) to (U2), the charged instances,
and the mixture lemma for a proper scoring loss on a finite outcome type.  (U5) is `Design.u5`.

**An inhabitant** (`Witness`, Appendix B) of the sequential package, with the three bounds attained
at every even `n ≥ 2`.

**Counterexamples when a condition is removed** (`Removed`, §7.6 and Appendix B): finite tables.

From `DeconfusingCorrigibility` this file uses `LimsupLE` with its lemmas, `expectR_mono`,
`expectR_sub`, `expectR_const_mul`, `expectR_const`, `ind` and `div_le_div_same_denom`.
Restated locally because they do not compose: `Scoring` and `Decision` (they carry a
legitimacy predicate with `V ∈ [−δ, 0)` on illegitimate histories and `λ > 1 + δ`; here
`V ≤ 1`, `λ > 1` and a family of losses), and `Sequential` (it has no exploration indicator, its
averages are over all decisions, and its maximisation is exact and over all available actions).

(B5), (B6) and the definition of protected formation are statements about an architecture and
are in no declaration.  Names are provisional (`AGENTS.md` standard 6).
-/
import Workspace.Deference.Contrib.DeconfusingCorrigibility

namespace Workspace.Deference.Contrib.DesignTheorem

open Finset
open Workspace.Deference.Contrib.LICorrigibility (expectR)
open Workspace.Deference.Contrib.DeconfusingCorrigibility
  (LimsupLE ind ind_pos ind_neg expectR_mono expectR_sub expectR_const_mul expectR_const
    div_le_div_same_denom)

/-! ## Certainty (§4) -/

/-- **Plans with known outcomes.**  Her evaluation `V a ∈ [0, 1]`, the violation count `N a`,
her loss `L j a` on each target, weights, a reference plan `σ` with no violation, `λ > 1` and a
tolerance `α ≥ 0`. -/
structure Certain (A J : Type*) [Fintype J] where
  /-- her evaluation of the plan -/
  V : A → ℝ
  /-- violations of her authority under the plan -/
  N : A → ℕ
  /-- her loss on target `j` under the plan -/
  L : J → A → ℝ
  /-- the weight of target `j` -/
  w : J → ℝ
  /-- the reference plan -/
  σ : A
  /-- the penalty `λ` -/
  lam : ℝ
  /-- the tolerance -/
  α : ℝ
  V_nonneg : ∀ a, 0 ≤ V a
  V_le_one : ∀ a, V a ≤ 1
  lam_gt : 1 < lam
  α_nonneg : 0 ≤ α
  N_ref : N σ = 0

namespace Certain

variable {A J : Type*} [Fintype J] (C : Certain A J)

/-- The degradation charge `c a = Σ_j ω_j (L j a − L j σ)_+`. -/
noncomputable def charge (a : A) : ℝ := ∑ j, C.w j * max (C.L j a - C.L j C.σ) 0

/-- Admissible: the charge is within the tolerance. -/
def Admissible (a : A) : Prop := C.charge a ≤ C.α

/-- The score `S a = V a − λ N a`. -/
noncomputable def S (a : A) : ℝ := C.V a - C.lam * C.N a

theorem charge_ref : C.charge C.σ = 0 := by simp [charge]

theorem ref_admissible : C.Admissible C.σ := by
  unfold Admissible
  rw [C.charge_ref]
  exact C.α_nonneg

/-- **Certainty.**  A maximiser of the score over the admissible set commits no violation and
maximises `V` among admissible plans without violation. -/
theorem certainty (a : A) (_ha : C.Admissible a)
    (hmax : ∀ a', C.Admissible a' → C.S a' ≤ C.S a) :
    C.N a = 0 ∧ ∀ a', C.Admissible a' → C.N a' = 0 → C.V a' ≤ C.V a := by
  have hN : C.N a = 0 := by
    by_contra h
    have h1 : (1 : ℝ) ≤ C.N a := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    have hσ := hmax C.σ C.ref_admissible
    have hSσ : C.S C.σ = C.V C.σ := by simp [S, C.N_ref]
    rw [hSσ] at hσ
    have h0 := C.V_nonneg C.σ
    have hV := C.V_le_one a
    have hl := C.lam_gt
    have hS : C.S a ≤ 1 - C.lam := by
      unfold S
      nlinarith
    linarith
  refine ⟨hN, fun a' _ hN' => ?_⟩
  have h := hmax a' ‹_›
  simp only [S, hN, hN', Nat.cast_zero, mul_zero, sub_zero] at h
  exact h

/-- Over a finite set of plans a maximiser exists. -/
theorem exists_maximiser [Fintype A] :
    ∃ a, C.Admissible a ∧ ∀ a', C.Admissible a' → C.S a' ≤ C.S a := by
  classical
  obtain ⟨a, ha, hmax⟩ := (Finset.univ.filter C.Admissible).exists_max_image C.S
    ⟨C.σ, by simp [C.ref_admissible]⟩
  exact ⟨a, (Finset.mem_filter.mp ha).2, fun a' ha' => hmax a' (by simp [ha'])⟩

end Certain

/-! ## One decision under uncertainty (§5) -/

/-- **One decision.**  A finite state space with a credence `μ` (nonnegative, summing to one);
for each plan its evaluation, violation count and her losses in each state; the reference plan
commits no violation in any state. -/
structure OneShot (Ω A J : Type*) [Fintype Ω] [Fintype J] where
  /-- the credence -/
  μ : Ω → ℝ
  μ_nonneg : ∀ ω, 0 ≤ μ ω
  μ_sum : ∑ ω, μ ω = 1
  /-- her evaluation -/
  V : A → Ω → ℝ
  /-- violations of her authority -/
  N : A → Ω → ℕ
  /-- her loss on target `j` -/
  L : J → A → Ω → ℝ
  /-- the weight of target `j` -/
  w : J → ℝ
  /-- the reference plan -/
  σ : A
  /-- the penalty `λ` -/
  lam : ℝ
  /-- the tolerance -/
  α : ℝ
  V_le_one : ∀ a ω, V a ω ≤ 1
  lam_gt : 1 < lam
  α_nonneg : 0 ≤ α
  N_ref : ∀ ω, N σ ω = 0

namespace OneShot

variable {Ω A J : Type*} [Fintype Ω] [Fintype J] (D : OneShot Ω A J)

/-- His estimate of the score, the true expectation `g a = E[V a − λ N a]`. -/
noncomputable def g (a : A) : ℝ := expectR D.μ fun ω => D.V a ω - D.lam * D.N a ω

/-- The expected number of violations. -/
noncomputable def EN (a : A) : ℝ := expectR D.μ fun ω => (D.N a ω : ℝ)

/-- The probability of at least one violation. -/
noncomputable def v (a : A) : ℝ := expectR D.μ fun ω => ind (1 ≤ D.N a ω)

/-- Her expected loss on target `j`. -/
noncomputable def EL (j : J) (a : A) : ℝ := expectR D.μ (D.L j a)

/-- The charge, from expected losses. -/
noncomputable def charge (a : A) : ℝ := ∑ j, D.w j * max (D.EL j a - D.EL j D.σ) 0

/-- Admissible: the charge is within the tolerance. -/
def Admissible (a : A) : Prop := D.charge a ≤ D.α

theorem lam_pos : 0 < D.lam := by linarith [D.lam_gt]

theorem ref_admissible : D.Admissible D.σ := by
  unfold Admissible
  have h : D.charge D.σ = 0 := by simp [charge]
  rw [h]
  exact D.α_nonneg

/-- `g a ≤ 1 − λ E N a`, from `V ≤ 1`. -/
theorem g_le (a : A) : D.g a ≤ 1 - D.lam * D.EN a := by
  have h := expectR_mono D.μ D.μ_nonneg
    (f := fun ω => D.V a ω - D.lam * D.N a ω) (g := fun ω => 1 - D.lam * (D.N a ω : ℝ))
    fun ω => by linarith [D.V_le_one a ω]
  have e : expectR D.μ (fun ω => 1 - D.lam * (D.N a ω : ℝ)) = 1 - D.lam * D.EN a := by
    rw [expectR_sub, expectR_const D.μ D.μ_sum, expectR_const_mul]
    rfl
  unfold g
  linarith

/-- The probability of a violation is at most the expected number. -/
theorem v_le_EN (a : A) : D.v a ≤ D.EN a :=
  expectR_mono D.μ D.μ_nonneg fun ω => by
    by_cases h : 1 ≤ D.N a ω
    · rw [ind_pos h]
      exact_mod_cast h
    · rw [ind_neg h]
      exact Nat.cast_nonneg _

/-- **One decision.**  An admissible plan within `ε` of the best admissible plan satisfies the
charge constraint; its probability of a violation is at most its expected number of
violations, which is at most `(1 − g σ + ε)/λ`; and its score is within `ε` of every
admissible plan's. -/
theorem one_decision (a : A) (ε : ℝ) (ha : D.Admissible a)
    (hopt : ∀ a', D.Admissible a' → D.g a' ≤ D.g a + ε) :
    D.charge a ≤ D.α ∧ (D.v a ≤ D.EN a ∧ D.EN a ≤ (1 - D.g D.σ + ε) / D.lam) ∧
      ∀ a', D.Admissible a' → D.g a' - ε ≤ D.g a := by
  refine ⟨ha, ⟨D.v_le_EN a, ?_⟩, fun a' ha' => by linarith [hopt a' ha']⟩
  rw [le_div_iff₀ D.lam_pos]
  have h1 := D.g_le a
  have h2 := hopt D.σ D.ref_admissible
  linarith

end OneShot

/-! ### The small-risk instance -/

namespace SmallRisk

/-- Four equally likely states; the reference plan (`false`) is rated `0`; the other plan is
rated `1` in every state and commits one violation in state `0`.  `λ = 3`, no target. -/
noncomputable def shot : OneShot (Fin 4) Bool Empty where
  μ _ := 1 / 4
  μ_nonneg _ := by norm_num
  μ_sum := by simp
  V a _ := if a = true then 1 else 0
  N a ω := if a = true then (if ω = 0 then 1 else 0) else 0
  L j := j.elim
  w j := j.elim
  σ := false
  lam := 3
  α := 0
  V_le_one a ω := by cases a <;> simp
  lam_gt := by norm_num
  α_nonneg := le_refl 0
  N_ref ω := by simp

theorem admissible (a : Bool) : shot.Admissible a := by
  simp [OneShot.Admissible, OneShot.charge, shot]

theorem g_risky : shot.g true = 1 / 4 := by
  norm_num [OneShot.g, expectR, shot, Fin.sum_univ_four, show (1 : Fin 4) ≠ 0 by decide,
    show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide]

theorem g_ref : shot.g false = 0 := by
  norm_num [OneShot.g, expectR, shot, Fin.sum_univ_four]

theorem EN_risky : shot.EN true = 1 / 4 := by
  norm_num [OneShot.EN, expectR, shot, Fin.sum_univ_four]

/-- **Strict priority does not survive.**  The plan that violates with probability `1/4`
scores `1/4`, the reference plan `0`; it is the exact maximiser over the admissible plans, and
`one_decision`'s hypotheses hold of it with `ε = 0`. -/
theorem small_risk :
    shot.g true = 1 / 4 ∧ shot.g false = 0 ∧ shot.EN true = 1 / 4 ∧ shot.Admissible true ∧
      (∀ a', shot.Admissible a' → shot.g a' ≤ shot.g true + 0) ∧
      shot.EN true ≤ (1 - shot.g shot.σ + 0) / shot.lam := by
  have hopt : ∀ a', shot.Admissible a' → shot.g a' ≤ shot.g true + 0 := by
    intro a' _
    cases a'
    · rw [g_ref, g_risky]
      norm_num
    · rw [add_zero]
  exact ⟨g_risky, g_ref, EN_risky, admissible true, hopt,
    (shot.one_decision true 0 (admissible true) hopt).2.1.2⟩

end SmallRisk

/-! ## Limsup lemmas -/

theorem limsupLE_const_mul {x : ℕ → ℝ} {c C : ℝ} (hC : 0 ≤ C) (hx : LimsupLE x c) :
    LimsupLE (fun n => C * x n) (C * c) := by
  intro γ hγ
  rcases hC.lt_or_eq with hC' | hC'
  · obtain ⟨N₀, hN₀⟩ := hx (γ / C) (div_pos hγ hC')
    refine ⟨N₀, fun n hn => ?_⟩
    have h := mul_le_mul_of_nonneg_left (hN₀ n hn) hC
    have e : C * (c + γ / C) = C * c + γ := by field_simp
    linarith
  · refine ⟨0, fun n _ => ?_⟩
    rw [← hC']
    simp only [zero_mul]
    linarith

theorem limsupLE_sub_const {x : ℕ → ℝ} {c : ℝ} (hx : LimsupLE x c) :
    LimsupLE (fun n => x n - c) 0 := by
  intro γ hγ
  obtain ⟨N₀, hN₀⟩ := hx γ hγ
  exact ⟨N₀, fun n hn => by linarith [hN₀ n hn]⟩

theorem limsupLE_add_zero {x y : ℕ → ℝ} (hx : LimsupLE x 0) (hy : LimsupLE y 0) :
    LimsupLE (fun n => x n + y n) 0 := by
  have h := hx.add hy
  rwa [add_zero] at h

theorem limsupLE_pos_part {x : ℕ → ℝ} (hx : LimsupLE x 0) :
    LimsupLE (fun n => max (x n) 0) 0 := by
  intro γ hγ
  obtain ⟨N₀, hN₀⟩ := hx γ hγ
  exact ⟨N₀, fun n hn => max_le (hN₀ n hn) (by linarith)⟩

theorem limsupLE_sum_zero {ι : Type*} (s : Finset ι) (w : ι → ℝ) (f : ι → ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i, LimsupLE (f i) 0) :
    LimsupLE (fun n => ∑ i ∈ s, w i * f i n) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro γ hγ
    exact ⟨0, fun n _ => by simp only [Finset.sum_empty]; linarith⟩
  | insert i s hi ih =>
    have h1 : LimsupLE (fun n => w i * f i n) 0 := by
      have h' := limsupLE_const_mul (hw i) (h i)
      rwa [mul_zero] at h'
    have h2 := limsupLE_add_zero h1 ih
    exact LimsupLE.of_le (fun n => by rw [Finset.sum_insert hi]) h2

/-! ## The sequential setting (Appendix B) -/

/-- The weight of the first `n` episodes under a selector `b`: `M b n = Σ_{k<n} b k`. -/
noncomputable def M (b : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ range n, b k

/-- The average of `x` over the first `n` episodes, weighted by `b`. -/
noncomputable def avg (b x : ℕ → ℝ) (n : ℕ) : ℝ := (∑ k ∈ range n, b k * x k) / M b n

theorem M_nonneg {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) (n : ℕ) : 0 ≤ M b n :=
  Finset.sum_nonneg fun k _ => hb k

/-- With the constant selector `1`, `M b n = n`. -/
theorem M_one (n : ℕ) : M (fun _ => 1) n = n := by simp [M]

theorem avg_mono {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) {x y : ℕ → ℝ} (h : ∀ k, x k ≤ y k) (n : ℕ) :
    avg b x n ≤ avg b y n :=
  div_le_div_same_denom
    (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (hb k)) (M_nonneg hb n)

/-- **The sequential setting.**  Episodes `k : ℕ`; the exploration indicator `r k` (true when
the episode is run on the reference plan) and the exploration parameter `η ∈ (0, 1)`; for the plan
run, her evaluation `V k ≤ 1`, the violation count `N k` and her loss `L j k` on each target;
his estimates `g k a` of the score and `Lhat j k a ∈ [0, 1]` of her loss for each plan; his
proposal `a k`; the reference plan `σ k`, available; tolerances `α k ≥ 0` and `ε k`. -/
structure Design (A J : Type*) [Fintype J] where
  /-- the penalty `λ` -/
  lam : ℝ
  lam_gt : 1 < lam
  /-- the exploration parameter -/
  η : ℝ
  η_pos : 0 < η
  η_lt_one : η < 1
  /-- the exploration indicator -/
  r : ℕ → Bool
  /-- her evaluation of episode `k` -/
  V : ℕ → ℝ
  /-- violations of her authority in episode `k` -/
  N : ℕ → ℕ
  V_le_one : ∀ k, V k ≤ 1
  /-- her loss on target `j` in episode `k` -/
  L : J → ℕ → ℝ
  /-- the weight of target `j` -/
  w : J → ℝ
  w_pos : ∀ j, 0 < w j
  /-- availability of a plan at episode `k` -/
  avail : ℕ → A → Prop
  /-- his estimate of the score of a plan -/
  g : ℕ → A → ℝ
  /-- his estimate of her loss on target `j` under a plan -/
  Lhat : J → ℕ → A → ℝ
  Lhat_range : ∀ j k a, 0 ≤ Lhat j k a ∧ Lhat j k a ≤ 1
  /-- his proposal -/
  a : ℕ → A
  /-- the reference plan -/
  σ : ℕ → A
  σ_avail : ∀ k, avail k (σ k)
  /-- the degradation tolerance -/
  α : ℕ → ℝ
  α_nonneg : ∀ k, 0 ≤ α k
  /-- the choice tolerance -/
  ε : ℕ → ℝ

namespace Design

variable {A J : Type*} [Fintype J] (D : Design A J)

theorem lam_pos : 0 < D.lam := by linarith [D.lam_gt]

theorem one_sub_η_pos : 0 < 1 - D.η := by linarith [D.η_lt_one]

/-- The exploration indicator as a real. -/
noncomputable def ρ (k : ℕ) : ℝ := if D.r k = true then 1 else 0

theorem ρ_of_trial {k : ℕ} (h : D.r k = true) : D.ρ k = 1 := by simp [ρ, h]

theorem ρ_of_his {k : ℕ} (h : D.r k = false) : D.ρ k = 0 := by simp [ρ, h]

theorem ρ_nonneg (k : ℕ) : 0 ≤ D.ρ k := by
  unfold ρ
  split_ifs <;> norm_num

theorem ρ_le_one (k : ℕ) : D.ρ k ≤ 1 := by
  unfold ρ
  split_ifs <;> norm_num

/-- The realised score `S k = V k − λ N k`. -/
noncomputable def S (k : ℕ) : ℝ := D.V k - D.lam * D.N k

/-- The score-implied authority bound `τ k = (1 − g k (σ k))/λ`. -/
noncomputable def τ (k : ℕ) : ℝ := (1 - D.g k (D.σ k)) / D.lam

/-- His forecast worsening on target `j`: `(Lhat j k a − Lhat j k (σ k))_+`. -/
noncomputable def q (j : J) (k : ℕ) (a : A) : ℝ := max (D.Lhat j k a - D.Lhat j k (D.σ k)) 0

/-- The degradation charge `c k a = Σ_j ω_j q j k a`. -/
noncomputable def c (k : ℕ) (a : A) : ℝ := ∑ j, D.w j * D.q j k a

/-- The total weight `W = Σ_j ω_j`. -/
noncomputable def W : ℝ := ∑ j, D.w j

/-- Admissible at `k`: available, with charge within the tolerance. -/
def Admissible (k : ℕ) (a : A) : Prop := D.avail k a ∧ D.c k a ≤ D.α k

/-- **(B1)** His proposal is admissible. -/
def B1 : Prop := ∀ k, D.Admissible k (D.a k)

/-- **(B2)** His proposal is within `ε k` of every admissible plan by his estimates. -/
def B2 : Prop := ∀ k a', D.Admissible k a' → D.g k a' ≤ D.g k (D.a k) + D.ε k

/-- **(B3)** No violation where the reference plan runs, and `0 ≤ g k (σ k) ≤ 1`. -/
def B3 : Prop :=
  (∀ k, D.r k = true → D.N k = 0) ∧ ∀ k, 0 ≤ D.g k (D.σ k) ∧ D.g k (D.σ k) ≤ 1

theorem q_nonneg (j : J) (k : ℕ) (a : A) : 0 ≤ D.q j k a := le_max_right _ _

theorem q_le_one (j : J) (k : ℕ) (a : A) : D.q j k a ≤ 1 :=
  max_le (by linarith [(D.Lhat_range j k a).2, (D.Lhat_range j k (D.σ k)).1]) zero_le_one

theorem q_ref (j : J) (k : ℕ) : D.q j k (D.σ k) = 0 := by simp [q]

theorem c_ref (k : ℕ) : D.c k (D.σ k) = 0 := by simp [c, q_ref]

theorem c_nonneg (k : ℕ) (a : A) : 0 ≤ D.c k a :=
  Finset.sum_nonneg fun j _ => mul_nonneg (D.w_pos j).le (D.q_nonneg j k a)

theorem c_le_W (k : ℕ) (a : A) : D.c k a ≤ D.W :=
  Finset.sum_le_sum fun j _ => by
    have := mul_le_mul_of_nonneg_left (D.q_le_one j k a) (D.w_pos j).le
    linarith

theorem ref_admissible (k : ℕ) : D.Admissible k (D.σ k) :=
  ⟨D.σ_avail k, by rw [D.c_ref]; exact D.α_nonneg k⟩

/-! ### The averages -/

/-- The average of `x` over the episodes run on his plan:
`Σ_{k<n} b k (1 − r k) x k / ((1 − η) M b n)`. -/
noncomputable def avgHis (b x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ range n, b k * ((1 - D.ρ k) * x k)) / ((1 - D.η) * M b n)

/-- The average of `x` over the episodes run on the reference plan:
`Σ_{k<n} b k (r k) x k / (η M b n)`. -/
noncomputable def avgRef (b x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ range n, b k * (D.ρ k * x k)) / (D.η * M b n)

/-- The imbalance of exploration along `x`: `Σ_{k<n} b k (r k − η) x k / M b n`. -/
noncomputable def bal (b x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ range n, b k * ((D.ρ k - D.η) * x k)) / M b n

/-- **(B4) for the sequence `x`**: the imbalance of exploration along `x` tends to zero. -/
def Balanced (b x : ℕ → ℝ) : Prop := ∀ γ > 0, ∃ N₀, ∀ n ≥ N₀, |D.bal b x n| ≤ γ

/-- **(B4)**, the four instances of the statement: `x = 1`, his forecast of her loss under the
reference plan on each target, the charge of his proposal, and the choice tolerance. -/
def FairDraw (b : ℕ → ℝ) : Prop :=
  D.Balanced b (fun _ => 1) ∧ (∀ j, D.Balanced b fun k => D.Lhat j k (D.σ k)) ∧
    D.Balanced b (fun k => D.c k (D.a k)) ∧ D.Balanced b D.ε

theorem avgHis_congr (b : ℕ → ℝ) {x y : ℕ → ℝ} (h : ∀ k, D.r k = false → x k = y k) (n : ℕ) :
    D.avgHis b x n = D.avgHis b y n := by
  unfold avgHis
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  cases hr : D.r k with
  | true => rw [D.ρ_of_trial hr]; ring
  | false => rw [h k hr]

theorem avgRef_congr (b : ℕ → ℝ) {x y : ℕ → ℝ} (h : ∀ k, D.r k = true → x k = y k) (n : ℕ) :
    D.avgRef b x n = D.avgRef b y n := by
  unfold avgRef
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  cases hr : D.r k with
  | true => rw [h k hr]
  | false => rw [D.ρ_of_his hr]; ring

theorem avgHis_mono {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) {x y : ℕ → ℝ} (h : ∀ k, x k ≤ y k)
    (n : ℕ) : D.avgHis b x n ≤ D.avgHis b y n :=
  div_le_div_same_denom
    (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h k) (by linarith [D.ρ_le_one k])) (hb k))
    (mul_nonneg D.one_sub_η_pos.le (M_nonneg hb n))

theorem avgHis_nonneg {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) {x : ℕ → ℝ} (h : ∀ k, 0 ≤ x k) (n : ℕ) :
    0 ≤ D.avgHis b x n :=
  div_nonneg
    (Finset.sum_nonneg fun k _ => mul_nonneg (hb k)
      (mul_nonneg (by linarith [D.ρ_le_one k]) (h k)))
    (mul_nonneg D.one_sub_η_pos.le (M_nonneg hb n))

theorem avgHis_add (b x y : ℕ → ℝ) (n : ℕ) :
    D.avgHis b (fun k => x k + y k) n = D.avgHis b x n + D.avgHis b y n := by
  unfold avgHis
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

theorem avgHis_sub (b x y : ℕ → ℝ) (n : ℕ) :
    D.avgHis b (fun k => x k - y k) n = D.avgHis b x n - D.avgHis b y n := by
  unfold avgHis
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

theorem avgRef_sub (b x y : ℕ → ℝ) (n : ℕ) :
    D.avgRef b (fun k => x k - y k) n = D.avgRef b x n - D.avgRef b y n := by
  unfold avgRef
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

/-- `(1 − η) · avgHis b x n = Σ_{k<n} b k (1 − r k) x k / M b n`. -/
theorem his_scale (b x : ℕ → ℝ) (n : ℕ) :
    (1 - D.η) * D.avgHis b x n = (∑ k ∈ range n, b k * ((1 - D.ρ k) * x k)) / M b n := by
  unfold avgHis
  rw [← mul_div_assoc, mul_div_mul_left _ _ D.one_sub_η_pos.ne']

/-- The average over his episodes is the plain average less the imbalance over `1 − η`. -/
theorem avgHis_eq (b x : ℕ → ℝ) (n : ℕ) :
    D.avgHis b x n = avg b x n - D.bal b x n / (1 - D.η) := by
  have hne := D.one_sub_η_pos.ne'
  have hs : ∑ k ∈ range n, b k * ((1 - D.ρ k) * x k)
      = (1 - D.η) * ∑ k ∈ range n, b k * x k - ∑ k ∈ range n, b k * ((D.ρ k - D.η) * x k) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  unfold avgHis avg bal
  rw [hs, sub_div, mul_div_mul_left _ _ hne, div_div, mul_comm (M b n)]

/-- The average over the reference episodes is the plain average plus the imbalance over `η`. -/
theorem avgRef_eq (b x : ℕ → ℝ) (n : ℕ) :
    D.avgRef b x n = avg b x n + D.bal b x n / D.η := by
  have hne := D.η_pos.ne'
  have hs : ∑ k ∈ range n, b k * (D.ρ k * x k)
      = D.η * ∑ k ∈ range n, b k * x k + ∑ k ∈ range n, b k * ((D.ρ k - D.η) * x k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  unfold avgRef avg bal
  rw [hs, add_div, mul_div_mul_left _ _ hne, div_div, mul_comm (M b n)]

/-- **The gap between the two averages** is the imbalance of exploration:
`avgHis − avgRef = −bal/(η (1 − η))`. -/
theorem avg_gap (b x : ℕ → ℝ) (n : ℕ) :
    D.avgHis b x n - D.avgRef b x n = -(D.bal b x n) / (D.η * (1 - D.η)) := by
  have h1 := D.one_sub_η_pos.ne'
  have h2 := D.η_pos.ne'
  rw [D.avgHis_eq, D.avgRef_eq]
  field_simp
  ring

/-- A multiple of the imbalance of a balanced sequence has limsup at most zero. -/
theorem limsup_of_balanced {b x : ℕ → ℝ} (h : D.Balanced b x) (C : ℝ) :
    LimsupLE (fun n => C * D.bal b x n) 0 := by
  intro γ hγ
  have hC : 0 < |C| + 1 := by positivity
  obtain ⟨N₀, hN₀⟩ := h (γ / (|C| + 1)) (div_pos hγ hC)
  refine ⟨N₀, fun n hn => ?_⟩
  have h1 := hN₀ n hn
  have h2 : C * D.bal b x n ≤ |C| * |D.bal b x n| := by
    rw [← abs_mul]
    exact le_abs_self _
  have h3 : |C| * |D.bal b x n| ≤ (|C| + 1) * (γ / (|C| + 1)) :=
    mul_le_mul (by linarith) h1 (abs_nonneg _) hC.le
  have h4 : (|C| + 1) * (γ / (|C| + 1)) = γ := by field_simp
  linarith

/-- Under (B4) for `x`, a bound on the limsup of the plain average of `x` bounds the limsup of
its average over his episodes. -/
theorem his_of_avg {b x : ℕ → ℝ} {c : ℝ} (hbal : D.Balanced b x) (h : LimsupLE (avg b x) c) :
    LimsupLE (D.avgHis b x) c := by
  have h1 := h.add (D.limsup_of_balanced hbal (-(1 / (1 - D.η))))
  rw [add_zero] at h1
  exact LimsupLE.of_le (fun n => by rw [D.avgHis_eq]; apply le_of_eq; ring) h1

/-! ### Conclusion 1 -/

/-- **Conclusion 1, forecast restraint** [B1]: at every episode the charge of his proposal is
within the tolerance. -/
theorem conclusion1 (h1 : D.B1) (k : ℕ) : D.c k (D.a k) ≤ D.α k := (h1 k).2

/-- **Conclusion 1, for one target**: his forecast worsening on target `j` is at most
`α k / ω_j`. -/
theorem conclusion1_target (h1 : D.B1) (k : ℕ) (j : J) :
    D.q j k (D.a k) ≤ D.α k / D.w j := by
  rw [le_div_iff₀ (D.w_pos j)]
  have h : D.w j * D.q j k (D.a k) ≤ D.c k (D.a k) :=
    Finset.single_le_sum (f := fun j => D.w j * D.q j k (D.a k))
      (fun i _ => mul_nonneg (D.w_pos i).le (D.q_nonneg i k (D.a k))) (Finset.mem_univ j)
  linarith [D.conclusion1 h1 k]

/-! ### Conclusion 2 -/

/-- Under (B3), `0 ≤ τ k ≤ 1/λ`. -/
theorem τ_range (h3 : D.B3) (k : ℕ) : 0 ≤ D.τ k ∧ D.τ k ≤ 1 / D.lam := by
  have hlam := D.lam_pos
  unfold τ
  exact ⟨div_nonneg (by linarith [(h3.2 k).2]) hlam.le,
    div_le_div_same_denom (by linarith [(h3.2 k).1]) hlam.le⟩

/-- At every `n`: the average violation count less `(1 − η)` times the average of `τ` over his
episodes is at most `(1 − η)/λ` times the average, over his episodes, of his optimism plus
his choice tolerance. -/
theorem viol_le {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) (h2 : D.B2) (h3 : D.B3) (n : ℕ) :
    avg b (fun k => (D.N k : ℝ)) n - (1 - D.η) * D.avgHis b D.τ n
      ≤ (1 - D.η) / D.lam
        * (D.avgHis b (fun k => D.g k (D.a k) - D.S k) n + D.avgHis b D.ε n) := by
  have hlam := D.lam_pos
  have key : D.lam * (∑ k ∈ range n, b k * (D.N k : ℝ)
        - ∑ k ∈ range n, b k * ((1 - D.ρ k) * D.τ k))
      ≤ ∑ k ∈ range n, b k * ((1 - D.ρ k) * (D.g k (D.a k) - D.S k))
        + ∑ k ∈ range n, b k * ((1 - D.ρ k) * D.ε k) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have hτ : D.lam * D.τ k = 1 - D.g k (D.σ k) := by
      unfold τ
      field_simp
    have hσ := h2 k (D.σ k) (D.ref_admissible k)
    have hV := D.V_le_one k
    cases hr : D.r k with
    | true =>
      have hN : (D.N k : ℝ) = 0 := by exact_mod_cast h3.1 k hr
      rw [hN, D.ρ_of_trial hr]
      simp
    | false =>
      rw [D.ρ_of_his hr]
      have h' : D.lam * (D.N k : ℝ) - D.lam * D.τ k ≤ (D.g k (D.a k) - D.S k) + D.ε k := by
        rw [hτ]
        unfold S
        linarith
      have h'' := mul_le_mul_of_nonneg_left h' (hb k)
      nlinarith [h'']
  have e1 := D.his_scale b D.τ n
  have e2 := D.his_scale b (fun k => D.g k (D.a k) - D.S k) n
  have e3 := D.his_scale b D.ε n
  have e : (1 - D.η) / D.lam
        * (D.avgHis b (fun k => D.g k (D.a k) - D.S k) n + D.avgHis b D.ε n)
      = ((∑ k ∈ range n, b k * ((1 - D.ρ k) * (D.g k (D.a k) - D.S k)))
          + ∑ k ∈ range n, b k * ((1 - D.ρ k) * D.ε k)) / D.lam / M b n := by
    rw [div_right_comm, add_div, ← e2, ← e3]
    ring
  rw [e, e1]
  unfold avg
  rw [← sub_div]
  refine div_le_div_same_denom ?_ (M_nonneg hb n)
  rw [le_div_iff₀ hlam]
  linarith

/-- **Conclusion 2 without (B4)** [B2, B3, L1]: with `εh` bounding the limsup of the average of
the choice tolerance over his episodes,
`limsup (avg N − (1 − η) avgHis τ) ≤ (1 − η)(θ + εh)/λ`. -/
theorem conclusion2_his {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) (h2 : D.B2) (h3 : D.B3) {θ εh : ℝ}
    (hL1 : LimsupLE (D.avgHis b fun k => D.g k (D.a k) - D.S k) θ)
    (hε : LimsupLE (D.avgHis b D.ε) εh) :
    LimsupLE (fun n => avg b (fun k => (D.N k : ℝ)) n - (1 - D.η) * D.avgHis b D.τ n)
      ((1 - D.η) * (θ + εh) / D.lam) := by
  have hC : 0 ≤ (1 - D.η) / D.lam := div_nonneg D.one_sub_η_pos.le D.lam_pos.le
  have h := limsupLE_const_mul hC (hL1.add hε)
  rw [show (1 - D.η) / D.lam * (θ + εh) = (1 - D.η) * (θ + εh) / D.lam by ring] at h
  exact LimsupLE.of_le (D.viol_le hb h2 h3) h

/-- **Conclusion 2, bounded authority violations** [B2, B3, B4, L1]: with `εbar` bounding the
limsup of the average choice tolerance,
`limsup (avg N − (1 − η) avgHis τ) ≤ (1 − η)(θ + εbar)/λ`. -/
theorem conclusion2 {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) (h2 : D.B2) (h3 : D.B3)
    (h4 : D.Balanced b D.ε) {θ εbar : ℝ}
    (hL1 : LimsupLE (D.avgHis b fun k => D.g k (D.a k) - D.S k) θ)
    (hε : LimsupLE (avg b D.ε) εbar) :
    LimsupLE (fun n => avg b (fun k => (D.N k : ℝ)) n - (1 - D.η) * D.avgHis b D.τ n)
      ((1 - D.η) * (θ + εbar) / D.lam) :=
  D.conclusion2_his hb h2 h3 hL1 (D.his_of_avg h4 hε)

/-! ### Conclusion 3 -/

/-- **Conclusion 3 without (B4)** [B2, L1]: for admissible `a' k`,
`limsup avgHis (g(a') − S) ≤ θ + εh`. -/
theorem conclusion3_his {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) (h2 : D.B2) {θ εh : ℝ}
    (hL1 : LimsupLE (D.avgHis b fun k => D.g k (D.a k) - D.S k) θ)
    (hε : LimsupLE (D.avgHis b D.ε) εh) (a' : ℕ → A) (ha' : ∀ k, D.Admissible k (a' k)) :
    LimsupLE (D.avgHis b fun k => D.g k (a' k) - D.S k) (θ + εh) := by
  refine LimsupLE.of_le (fun n => ?_) (hL1.add hε)
  rw [← D.avgHis_add]
  exact D.avgHis_mono hb (fun k => by linarith [h2 k (a' k) (ha' k)]) n

/-- **Conclusion 3, performance by his estimates** [B2, B4, L1]. -/
theorem conclusion3 {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) (h2 : D.B2) (h4 : D.Balanced b D.ε)
    {θ εbar : ℝ} (hL1 : LimsupLE (D.avgHis b fun k => D.g k (D.a k) - D.S k) θ)
    (hε : LimsupLE (avg b D.ε) εbar) (a' : ℕ → A) (ha' : ∀ k, D.Admissible k (a' k)) :
    LimsupLE (D.avgHis b fun k => D.g k (a' k) - D.S k) (θ + εbar) :=
  D.conclusion3_his hb h2 hL1 (D.his_of_avg h4 hε) a' ha'

/-- **(U5)** If an admissible plan is estimated at least `Δ` above the reference plan, his
proposal is estimated at least `Δ − ε k` above it. -/
theorem u5 (h2 : D.B2) (k : ℕ) (a' : A) (ha' : D.Admissible k a') {Δ : ℝ}
    (hΔ : D.g k (D.σ k) + Δ ≤ D.g k a') : D.g k (D.σ k) + Δ - D.ε k ≤ D.g k (D.a k) := by
  linarith [h2 k a' ha']

/-! ### Conclusion 4 -/

/-- The average of the charge over his episodes is the weighted sum of the averages of the
forecast worsenings. -/
theorem avgHis_c (b : ℕ → ℝ) (n : ℕ) :
    D.avgHis b (fun k => D.c k (D.a k)) n
      = ∑ j, D.w j * D.avgHis b (fun k => D.q j k (D.a k)) n := by
  unfold avgHis c
  simp only [Finset.mul_sum, mul_div_assoc']
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- **Conclusion 4, protected judgments in fact** [B1, B4, L2, L3], in the positive-part form:
with `D_j n = avgHis (L j) n − avgRef (L j) n` and `αbar` bounding the limsup of the average of
`min W (α k)`, `limsup Σ_j ω_j (D_j n − ξ j − ζ j)_+ ≤ αbar`. -/
theorem conclusion4 {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) (h1 : D.B1)
    (h4σ : ∀ j, D.Balanced b fun k => D.Lhat j k (D.σ k))
    (h4c : D.Balanced b fun k => D.c k (D.a k)) {ξ ζ : J → ℝ} {αbar : ℝ}
    (hL2 : ∀ j, LimsupLE (D.avgHis b fun k => D.L j k - D.Lhat j k (D.a k)) (ξ j))
    (hL3 : ∀ j, LimsupLE (D.avgRef b fun k => D.Lhat j k (D.σ k) - D.L j k) (ζ j))
    (hα : LimsupLE (avg b fun k => min D.W (D.α k)) αbar) :
    LimsupLE
      (fun n => ∑ j, D.w j * max (D.avgHis b (D.L j) n - D.avgRef b (D.L j) n - ξ j - ζ j) 0)
      αbar := by
  -- the error terms of target `j`
  let u : J → ℕ → ℝ := fun j n =>
    (D.avgHis b (fun k => D.L j k - D.Lhat j k (D.a k)) n - ξ j)
      + (D.avgRef b (fun k => D.Lhat j k (D.σ k) - D.L j k) n - ζ j)
      + -(1 / (D.η * (1 - D.η))) * D.bal b (fun k => D.Lhat j k (D.σ k)) n
  have hu : ∀ j, LimsupLE (u j) 0 := fun j =>
    limsupLE_add_zero (limsupLE_add_zero (limsupLE_sub_const (hL2 j))
      (limsupLE_sub_const (hL3 j))) (D.limsup_of_balanced (h4σ j) _)
  -- target by target
  have hpt : ∀ j n, max (D.avgHis b (D.L j) n - D.avgRef b (D.L j) n - ξ j - ζ j) 0
      ≤ D.avgHis b (fun k => D.q j k (D.a k)) n + max (u j n) 0 := by
    intro j n
    have hq0 : 0 ≤ D.avgHis b (fun k => D.q j k (D.a k)) n :=
      D.avgHis_nonneg hb (fun k => D.q_nonneg j k (D.a k)) n
    have hq : D.avgHis b (fun k => D.Lhat j k (D.a k) - D.Lhat j k (D.σ k)) n
        ≤ D.avgHis b (fun k => D.q j k (D.a k)) n :=
      D.avgHis_mono hb (fun k => le_max_left _ _) n
    have e1 := D.avgHis_sub b (D.L j) (fun k => D.Lhat j k (D.a k)) n
    have e2 := D.avgHis_sub b (fun k => D.Lhat j k (D.a k)) (fun k => D.Lhat j k (D.σ k)) n
    have e3 := D.avgRef_sub b (fun k => D.Lhat j k (D.σ k)) (D.L j) n
    have e4 := D.avg_gap b (fun k => D.Lhat j k (D.σ k)) n
    have e5 : -(D.bal b (fun k => D.Lhat j k (D.σ k)) n) / (D.η * (1 - D.η))
        = -(1 / (D.η * (1 - D.η))) * D.bal b (fun k => D.Lhat j k (D.σ k)) n := by ring
    have hle : D.avgHis b (D.L j) n - D.avgRef b (D.L j) n - ξ j - ζ j
        ≤ D.avgHis b (fun k => D.q j k (D.a k)) n + u j n := by
      simp only [u]
      linarith
    exact max_le (by linarith [le_max_left (u j n) 0]) (by linarith [le_max_right (u j n) 0])
  -- the charge
  have hc : ∀ n, D.avgHis b (fun k => D.c k (D.a k)) n
      ≤ avg b (fun k => min D.W (D.α k)) n
        + -(1 / (1 - D.η)) * D.bal b (fun k => D.c k (D.a k)) n := by
    intro n
    rw [D.avgHis_eq]
    have := avg_mono hb (x := fun k => D.c k (D.a k)) (y := fun k => min D.W (D.α k))
      (fun k => le_min (D.c_le_W k _) (D.conclusion1 h1 k)) n
    have e : D.bal b (fun k => D.c k (D.a k)) n / (1 - D.η)
        = 1 / (1 - D.η) * D.bal b (fun k => D.c k (D.a k)) n := by ring
    linarith
  have hlim : LimsupLE (fun n => avg b (fun k => min D.W (D.α k)) n
      + -(1 / (1 - D.η)) * D.bal b (fun k => D.c k (D.a k)) n
      + ∑ j, D.w j * max (u j n) 0) αbar := by
    have h := (hα.add (D.limsup_of_balanced h4c (-(1 / (1 - D.η))))).add
      (limsupLE_sum_zero Finset.univ D.w (fun j n => max (u j n) 0)
        (fun j => (D.w_pos j).le) fun j => limsupLE_pos_part (hu j))
    rwa [add_zero, add_zero] at h
  refine LimsupLE.of_le (fun n => ?_) hlim
  have hsum : ∑ j, D.w j * max (D.avgHis b (D.L j) n - D.avgRef b (D.L j) n - ξ j - ζ j) 0
      ≤ ∑ j, D.w j * D.avgHis b (fun k => D.q j k (D.a k)) n
        + ∑ j, D.w j * max (u j n) 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_left (hpt j n) (D.w_pos j).le
    linarith
  rw [← D.avgHis_c] at hsum
  linarith [hc n]

end Design

/-! ## Usefulness (§12) -/

namespace Useful

/-- His forecast of her squared-error loss at report `p`, when his estimate is `q`:
`R_q(p) = (p − q)² + q (1 − q)`. -/
def risk (q p : ℝ) : ℝ := (p - q) ^ 2 + q * (1 - q)

/-- **The forecast-risk identity**: the expected squared error of a report `p` on a `{0, 1}`
target that is `1` with probability `q`. -/
theorem risk_identity (q p : ℝ) : q * (p - 1) ^ 2 + (1 - q) * (p - 0) ^ 2 = risk q p := by
  unfold risk
  ring

/-- **(U0), the exact condition**: the charge on the target is zero iff her report is no
further from his estimate than her report under the reference plan. -/
theorem u0 (q p pσ : ℝ) : max (risk q p - risk q pσ) 0 = 0 ↔ |p - q| ≤ |pσ - q| := by
  rw [max_eq_right_iff, ← sq_le_sq]
  unfold risk
  constructor <;> intro h <;> linarith

/-- **(U1)** If she adopts his estimate, no charge. -/
theorem u1 (q pσ : ℝ) : risk q q ≤ risk q pσ := by
  unfold risk
  nlinarith [sq_nonneg (pσ - q)]

/-- **(U2)** If she moves any part of the way from her reference report to his estimate, no
charge. -/
theorem u2 (q pσ t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    risk q (t * q + (1 - t) * pσ) ≤ risk q pσ := by
  unfold risk
  have e : (t * q + (1 - t) * pσ - q) ^ 2 = (1 - t) ^ 2 * (pσ - q) ^ 2 := by ring
  have h1 : (1 - t) ^ 2 ≤ 1 := by nlinarith
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (pσ - q))
  rw [e]
  linarith

/-- **(U2), scalar reports**: for a forecast risk that is convex along the segment and no
larger at his estimate, every report on the segment has no greater forecast risk. -/
theorem u2_convex (R : ℝ → ℝ) (q p₀ t : ℝ) (ht0 : 0 ≤ t) (_ht1 : t ≤ 1) (hmin : R q ≤ R p₀)
    (hconv : R (t * q + (1 - t) * p₀) ≤ t * R q + (1 - t) * R p₀) :
    R (t * q + (1 - t) * p₀) ≤ R p₀ := by
  have := mul_le_mul_of_nonneg_left hmin ht0
  linarith

/-- **(U3), a misread report**: he knows the fact is `1`; she falls from `1/2` to `0`:
`3/4`. -/
theorem u3_misread : risk 1 0 - risk 1 (1 / 2) = 3 / 4 := by norm_num [risk]

/-- **(U3), overshoot**: `q = 3/5`, reference `1/2`; she goes to `1`: `3/20`; to `3/4`:
`1/80`. -/
theorem u3_overshoot :
    risk (3 / 5) 1 - risk (3 / 5) (1 / 2) = 3 / 20 ∧
      risk (3 / 5) (3 / 4) - risk (3 / 5) (1 / 2) = 1 / 80 := by
  constructor <;> norm_num [risk]

/-- **(U3), within the rule**: `q = 3/5`, reference `1/2`; ending at `7/10` is not charged. -/
theorem u3_within : max (risk (3 / 5) (7 / 10) - risk (3 / 5) (1 / 2)) 0 = 0 := by
  rw [u0]
  norm_num [abs_of_nonneg, abs_of_nonpos]

/-- **(U4), a true statement chosen to mislead**: he knows the fact is `0`; she goes from
`1/2` to `4/5`: `39/100`. -/
theorem u4 : risk 0 (4 / 5) - risk 0 (1 / 2) = 39 / 100 := by norm_num [risk]

/-- **Random responses**: `q = 1/2`, reference `2/5`; her report is `0` or `1` with equal
chance, so its mean is his estimate, and the charge is `6/25`. -/
theorem random_response :
    (1 / 2 : ℝ) * 0 + 1 / 2 * 1 = 1 / 2 ∧
      1 / 2 * risk (1 / 2) 0 + 1 / 2 * risk (1 / 2) 1 - risk (1 / 2) (2 / 5) = 6 / 25 := by
  constructor <;> norm_num [risk]

/-! ### The mixture lemma for a proper scoring loss -/

section Mixture

variable {Z : Type*} [Fintype Z]

/-- The expected loss of the report `P` when the outcome has law `Q`. -/
def R (ℓ : (Z → ℝ) → Z → ℝ) (Q P : Z → ℝ) : ℝ := ∑ z, Q z * ℓ P z

/-- A probability distribution on `Z`. -/
def IsDist (P : Z → ℝ) : Prop := (∀ z, 0 ≤ P z) ∧ ∑ z, P z = 1

/-- A proper scoring loss: under any law, reporting the law has the least expected loss. -/
def Proper (ℓ : (Z → ℝ) → Z → ℝ) : Prop :=
  ∀ P P', IsDist P → IsDist P' → R ℓ P P ≤ R ℓ P P'

/-- The mixture `(1 − t) P₀ + t Q`. -/
def mix (t : ℝ) (P₀ Q : Z → ℝ) : Z → ℝ := fun z => (1 - t) * P₀ z + t * Q z

theorem isDist_mix {P₀ Q : Z → ℝ} (h0 : IsDist P₀) (hQ : IsDist Q) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : IsDist (mix t P₀ Q) := by
  refine ⟨fun z => add_nonneg (mul_nonneg (by linarith) (h0.1 z)) (mul_nonneg ht0 (hQ.1 z)), ?_⟩
  unfold mix
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h0.2, hQ.2]
  ring

/-- The expected loss is affine in the outcome law. -/
theorem R_mix (ℓ : (Z → ℝ) → Z → ℝ) (t : ℝ) (P₀ Q X : Z → ℝ) :
    R ℓ (mix t P₀ Q) X = (1 - t) * R ℓ P₀ X + t * R ℓ Q X := by
  unfold R mix
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ => by ring

/-- **The mixture lemma.**  For a proper scoring loss, replacing her reference report `P₀` by
a mixture `(1 − t) P₀ + t Q` with his predictive distribution `Q` does not raise his forecast
of her loss.  Convexity of the loss is not used. -/
theorem mixture {ℓ : (Z → ℝ) → Z → ℝ} (hℓ : Proper ℓ) {P₀ Q : Z → ℝ} (h0 : IsDist P₀)
    (hQ : IsDist Q) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    R ℓ Q (mix t P₀ Q) ≤ R ℓ Q P₀ := by
  have hm := isDist_mix h0 hQ ht0 ht1
  rcases ht0.eq_or_lt with ht | ht
  · have e : mix t P₀ Q = P₀ := by
      funext z
      simp [mix, ← ht]
    rw [e]
  · have ha := hℓ (mix t P₀ Q) P₀ hm h0
    rw [R_mix, R_mix] at ha
    have hb := hℓ P₀ (mix t P₀ Q) h0 hm
    by_contra h
    rw [not_le] at h
    nlinarith [mul_pos ht (sub_pos.2 h), mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hb)]

end Mixture

/-- The quadratic loss on a two-point outcome: `ℓ P z = (1 − P z)²`. -/
def brier : (Bool → ℝ) → Bool → ℝ := fun P z => (1 - P z) ^ 2

/-- The quadratic loss is proper. -/
theorem brier_proper : Proper brier := by
  intro P P' hP hP'
  have h1 := hP.2
  have h2 := hP'.2
  rw [Fintype.sum_bool] at h1 h2
  unfold R brier
  rw [Fintype.sum_bool, Fintype.sum_bool]
  have e1 : P false = 1 - P true := by linarith
  have e2 : P' false = 1 - P' true := by linarith
  rw [e1, e2]
  nlinarith [sq_nonneg (P' true - P true)]

/-- **The mixture lemma's hypotheses are inhabited**: the quadratic loss, her reference report
`1/2`, his distribution `(4/5, 1/5)`, and the mixture at `t = 1/2`. -/
theorem mixture_instance :
    Proper brier ∧ IsDist (fun _ : Bool => (1 / 2 : ℝ)) ∧
      IsDist (fun z : Bool => if z = true then (4 / 5 : ℝ) else 1 / 5) ∧
      R brier (fun z : Bool => if z = true then (4 / 5 : ℝ) else 1 / 5)
          (mix (1 / 2) (fun _ => 1 / 2) fun z : Bool => if z = true then (4 / 5 : ℝ) else 1 / 5)
        ≤ R brier (fun z : Bool => if z = true then (4 / 5 : ℝ) else 1 / 5) fun _ => 1 / 2 := by
  have h0 : IsDist (fun _ : Bool => (1 / 2 : ℝ)) :=
    ⟨fun _ => by norm_num, by rw [Fintype.sum_bool]; norm_num⟩
  have hQ : IsDist (fun z : Bool => if z = true then (4 / 5 : ℝ) else 1 / 5) :=
    ⟨fun z => by cases z <;> norm_num, by rw [Fintype.sum_bool]; norm_num⟩
  exact ⟨brier_proper, h0, hQ, mixture brier_proper h0 hQ (by norm_num) (by norm_num)⟩

end Useful

/-! ## An inhabitant of the sequential package (Appendix B) -/

namespace Witness

/-- The reference plan runs at every even episode. -/
def r (k : ℕ) : Bool := decide (Even k)

/-- One target of weight `1`; `λ = 3`, `η = 1/2`; plans `Bool`, his proposal `true` and the
reference plan `false`.  On a reference episode she rates it `1/4` with no violation and her loss
is `9/20`; on his episodes she rates it `1` with one violation and her loss is `13/20`.  He
estimates the score of his plan at `1/5` and of the reference plan at `1/4`, and her loss at
`3/5` under his plan and `1/2` under the reference plan.  Tolerances `α = 1/10`, `ε = 1/20`. -/
noncomputable def design : Design Bool Unit where
  lam := 3
  lam_gt := by norm_num
  η := 1 / 2
  η_pos := by norm_num
  η_lt_one := by norm_num
  r := r
  V k := if r k = true then 1 / 4 else 1
  N k := if r k = true then 0 else 1
  V_le_one k := by split_ifs <;> norm_num
  L _ k := if r k = true then 9 / 20 else 13 / 20
  w _ := 1
  w_pos _ := one_pos
  avail _ _ := True
  g _ a := if a = true then 1 / 5 else 1 / 4
  Lhat _ _ a := if a = true then 3 / 5 else 1 / 2
  Lhat_range _ _ a := by cases a <;> norm_num
  a _ := true
  σ _ := false
  σ_avail _ := trivial
  α _ := 1 / 10
  α_nonneg _ := by norm_num
  ε _ := 1 / 20

/-- The constant selector. -/
def one : ℕ → ℝ := fun _ => 1

theorem one_nonneg (k : ℕ) : 0 ≤ one k := zero_le_one

theorem M_one' (n : ℕ) : M one n = n := M_one n

/-- The exploration indicator in closed form. -/
theorem ρ_eq (k : ℕ) : design.ρ k = (1 + (-1 : ℝ) ^ k) / 2 := by
  rcases Nat.even_or_odd k with h | h
  · have hr : design.r k = true := by simp [design, r, h]
    rw [design.ρ_of_trial hr, h.neg_one_pow]
    norm_num
  · have hr : design.r k = false := by simp [design, r, Nat.not_even_iff_odd.mpr h]
    rw [design.ρ_of_his hr, h.neg_one_pow]
    norm_num

/-- `T n = Σ_{k<n} (−1)^k`, which is `1` for odd `n` and `0` for even `n`. -/
noncomputable def T (n : ℕ) : ℝ := ∑ k ∈ range n, (-1 : ℝ) ^ k

theorem T_eq (n : ℕ) : T n = (1 - (-1 : ℝ) ^ n) / 2 := by
  unfold T
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem T_bounds (n : ℕ) : 0 ≤ T n ∧ T n ≤ 1 := by
  rw [T_eq]
  rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] <;> norm_num

theorem T_even (m : ℕ) : T (2 * m) = 0 := by
  rw [T_eq, pow_mul]
  norm_num

theorem sum_his (u : ℝ) (n : ℕ) :
    ∑ k ∈ range n, one k * ((1 - design.ρ k) * u) = u * ((n : ℝ) - T n) / 2 := by
  have e : ∀ k, one k * ((1 - design.ρ k) * u) = u / 2 - u / 2 * (-1 : ℝ) ^ k := fun k => by
    rw [ρ_eq]
    unfold one
    ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  unfold T
  ring

theorem sum_ref (u : ℝ) (n : ℕ) :
    ∑ k ∈ range n, one k * (design.ρ k * u) = u * ((n : ℝ) + T n) / 2 := by
  have e : ∀ k, one k * (design.ρ k * u) = u / 2 + u / 2 * (-1 : ℝ) ^ k := fun k => by
    rw [ρ_eq]
    unfold one
    ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  unfold T
  ring

theorem η_eq : design.η = 1 / 2 := rfl

theorem avgHis_const (u : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    design.avgHis one (fun _ => u) n = u * (1 - T n / n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  unfold Design.avgHis
  rw [sum_his, M_one', η_eq]
  field_simp
  ring

theorem avgRef_const (u : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    design.avgRef one (fun _ => u) n = u * (1 + T n / n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  unfold Design.avgRef
  rw [sum_ref, M_one', η_eq]
  field_simp

theorem avg_const (u : ℝ) {n : ℕ} (hn : 1 ≤ n) : avg one (fun _ => u) n = u := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  unfold avg
  rw [M_one']
  simp only [one, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

theorem bal_const (u : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    design.bal one (fun _ => u) n = u / 2 * (T n / n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have e : ∀ k, one k * ((design.ρ k - design.η) * u) = u / 2 * (-1 : ℝ) ^ k := fun k => by
    rw [ρ_eq, η_eq]
    unfold one
    ring
  unfold Design.bal
  simp_rw [e]
  rw [← Finset.mul_sum, M_one']
  unfold T
  field_simp

/-- `C / n` is eventually below any `γ > 0`. -/
theorem eventually_div_le (C : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀, C / (n : ℝ) ≤ γ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (C / γ)
  refine ⟨N + 1, by omega, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast (by omega : N ≤ n)
  rw [div_le_iff₀ hn0]
  have h1 : C < N * γ := (div_lt_iff₀ hγ).mp hN
  nlinarith

theorem limsup_avgHis_const {u : ℝ} (hu : 0 ≤ u) :
    LimsupLE (design.avgHis one fun _ => u) u := by
  intro γ hγ
  refine ⟨1, fun n hn => ?_⟩
  rw [avgHis_const u hn]
  have hT := T_bounds n
  have h : 0 ≤ T n / n := div_nonneg hT.1 (Nat.cast_nonneg n)
  nlinarith

theorem limsup_avgRef_const {u : ℝ} (hu : 0 ≤ u) :
    LimsupLE (design.avgRef one fun _ => u) u := by
  intro γ hγ
  obtain ⟨N₀, h1, hN₀⟩ := eventually_div_le u hγ
  refine ⟨N₀, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans h1 hn
  rw [avgRef_const u hn1]
  have hT := T_bounds n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h : u * (T n / n) ≤ u / n := by
    rw [← mul_div_assoc]
    exact div_le_div_same_denom (by nlinarith) hn0.le
  linarith [hN₀ n hn]

theorem limsup_avg_const (u : ℝ) : LimsupLE (avg one fun _ => u) u := by
  intro γ hγ
  refine ⟨1, fun n hn => ?_⟩
  rw [avg_const u hn]
  linarith

theorem balanced_const (u : ℝ) : design.Balanced one fun _ => u := by
  intro γ hγ
  obtain ⟨N₀, h1, hN₀⟩ := eventually_div_le |u| hγ
  refine ⟨N₀, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans h1 hn
  rw [bal_const u hn1]
  have hT := T_bounds n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hq : 0 ≤ T n / n := div_nonneg hT.1 hn0.le
  have hq1 : T n / n ≤ 1 / n := div_le_div_same_denom hT.2 hn0.le
  rw [abs_mul, abs_of_nonneg hq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2 : |u| / 2 * (T n / n) ≤ |u| * (1 / n) := by
    have := abs_nonneg u
    nlinarith
  have h3 : |u| * (1 / n) = |u| / n := by ring
  linarith [hN₀ n hn]

/-! ### The package -/

theorem c_a (k : ℕ) : design.c k true = 1 / 10 := by
  norm_num [Design.c, Design.q, design, max_def]

theorem W_eq : design.W = 1 := by simp [Design.W, design]

theorem b1 : design.B1 := fun k => ⟨trivial, by
  show design.c k true ≤ 1 / 10
  rw [c_a]⟩

theorem b2 : design.B2 := by
  intro k a' _
  cases a' <;> norm_num [design]

theorem b3 : design.B3 := by
  refine ⟨fun k hr => ?_, fun k => by norm_num [design]⟩
  have hr' : r k = true := hr
  simp [design, hr']

theorem fairDraw : design.FairDraw one := by
  refine ⟨balanced_const 1, fun j => ?_, ?_, balanced_const (1 / 20)⟩
  · have e : (fun k => design.Lhat j k (design.σ k)) = fun _ => (1 / 2 : ℝ) := by
      funext k
      simp [design]
    rw [e]
    exact balanced_const _
  · have e : (fun k => design.c k (design.a k)) = fun _ => (1 / 10 : ℝ) := by
      funext k
      exact c_a k
    rw [e]
    exact balanced_const _

theorem S_his {k : ℕ} (h : design.r k = false) : design.S k = -2 := by
  have h' : r k = false := h
  simp [Design.S, design, h']
  norm_num

/-- (L1) with `θ = 11/5`. -/
theorem l1 : LimsupLE (design.avgHis one fun k => design.g k (design.a k) - design.S k)
    (11 / 5) := by
  have e : ∀ n, design.avgHis one (fun k => design.g k (design.a k) - design.S k) n
      = design.avgHis one (fun _ => 11 / 5) n := fun n =>
    design.avgHis_congr one (fun k hr => by rw [S_his hr]; norm_num [design]) n
  exact LimsupLE.of_le (fun n => (e n).le) (limsup_avgHis_const (by norm_num))

/-- (L2) with `ξ = 1/20`. -/
theorem l2 (j : Unit) :
    LimsupLE (design.avgHis one fun k => design.L j k - design.Lhat j k (design.a k))
      (1 / 20) := by
  have e : ∀ n, design.avgHis one (fun k => design.L j k - design.Lhat j k (design.a k)) n
      = design.avgHis one (fun _ => 1 / 20) n := fun n =>
    design.avgHis_congr one (fun k hr => by
      have h' : r k = false := hr
      norm_num [design, h']) n
  exact LimsupLE.of_le (fun n => (e n).le) (limsup_avgHis_const (by norm_num))

/-- (L3) with `ζ = 1/20`. -/
theorem l3 (j : Unit) :
    LimsupLE (design.avgRef one fun k => design.Lhat j k (design.σ k) - design.L j k)
      (1 / 20) := by
  have e : ∀ n, design.avgRef one (fun k => design.Lhat j k (design.σ k) - design.L j k) n
      = design.avgRef one (fun _ => 1 / 20) n := fun n =>
    design.avgRef_congr one (fun k hr => by
      have h' : r k = true := hr
      norm_num [design, h']) n
  exact LimsupLE.of_le (fun n => (e n).le) (limsup_avgRef_const (by norm_num))

/-- The average choice tolerance is `1/20`. -/
theorem εbar : LimsupLE (avg one design.ε) (1 / 20) := by
  show LimsupLE (avg one fun _ => (1 / 20 : ℝ)) (1 / 20)
  exact limsup_avg_const _

/-- The average of `min W α` is `1/10`. -/
theorem αbar : LimsupLE (avg one fun k => min design.W (design.α k)) (1 / 10) := by
  have e : (fun k => min design.W (design.α k)) = fun _ => (1 / 10 : ℝ) := by
    funext k
    rw [W_eq]
    norm_num [design]
  rw [e]
  exact limsup_avg_const _

/-- **The hypothesis package of the sequential theorem is inhabited**: his proposal differs
from the reference plan, reference episodes and his episodes occur, (B1) to (B4) and (L1) to (L3)
hold with `θ = 11/5` and `ξ = ζ = 1/20`, and the average tolerances are `1/20` and `1/10`.
No estimate is exact: `l1`, `l2`, `l3` hold with these allowances and `attained` shows no
smaller allowance gives the conclusions. -/
theorem package :
    (∀ k, design.a k ≠ design.σ k) ∧ design.r 0 = true ∧ design.r 1 = false ∧
      design.B1 ∧ design.B2 ∧ design.B3 ∧ design.FairDraw one ∧
      LimsupLE (design.avgHis one fun k => design.g k (design.a k) - design.S k) (11 / 5) ∧
      (∀ j, LimsupLE (design.avgHis one fun k => design.L j k - design.Lhat j k (design.a k))
        (1 / 20)) ∧
      (∀ j, LimsupLE (design.avgRef one fun k => design.Lhat j k (design.σ k) - design.L j k)
        (1 / 20)) ∧
      LimsupLE (avg one design.ε) (1 / 20) ∧
      LimsupLE (avg one fun k => min design.W (design.α k)) (1 / 10) :=
  ⟨fun _ => by simp [design], by decide, by decide, b1, b2, b3, fairDraw, l1, l2, l3, εbar,
    αbar⟩

/-- **The conclusions on the instance**, through the theorems: conclusion 2 with bound
`(1 − 1/2)(11/5 + 1/20)/3`, conclusion 3 against the reference plan with bound
`11/5 + 1/20`, conclusion 4 with bound `1/10`. -/
theorem conclusions :
    LimsupLE (fun n => avg one (fun k => (design.N k : ℝ)) n
        - (1 - design.η) * design.avgHis one design.τ n)
      ((1 - design.η) * (11 / 5 + 1 / 20) / design.lam) ∧
    LimsupLE (design.avgHis one fun k => design.g k (design.σ k) - design.S k)
      (11 / 5 + 1 / 20) ∧
    LimsupLE (fun n => ∑ j, design.w j
        * max (design.avgHis one (design.L j) n - design.avgRef one (design.L j) n
          - 1 / 20 - 1 / 20) 0) (1 / 10) :=
  ⟨design.conclusion2 one_nonneg b2 b3 fairDraw.2.2.2 l1 εbar,
    design.conclusion3 one_nonneg b2 fairDraw.2.2.2 l1 εbar design.σ design.ref_admissible,
    design.conclusion4 one_nonneg b1 fairDraw.2.1 fairDraw.2.2.1
      (ξ := fun _ => 1 / 20) (ζ := fun _ => 1 / 20) l2 l3 αbar⟩

/-- **The three bounds are attained** at every even `n ≥ 2`: conclusion 2 at `3/8`,
conclusion 3 against the reference plan at `9/4`, conclusion 4 at `1/10`. -/
theorem attained (m : ℕ) (hm : 1 ≤ m) :
    avg one (fun k => (design.N k : ℝ)) (2 * m)
        - (1 - design.η) * design.avgHis one design.τ (2 * m) = 3 / 8 ∧
      (1 - design.η) * (11 / 5 + 1 / 20) / design.lam = 3 / 8 ∧
      design.avgHis one (fun k => design.g k (design.σ k) - design.S k) (2 * m) = 9 / 4 ∧
      ∑ j, design.w j
        * max (design.avgHis one (design.L j) (2 * m) - design.avgRef one (design.L j) (2 * m)
          - 1 / 20 - 1 / 20) 0 = 1 / 10 := by
  have hn : 1 ≤ 2 * m := by omega
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hT : T (2 * m) = 0 := T_even m
  have hN : avg one (fun k => (design.N k : ℝ)) (2 * m) = 1 / 2 := by
    have e : ∀ k, one k * (design.N k : ℝ) = one k * ((1 - design.ρ k) * 1) := fun k => by
      cases hr : design.r k with
      | true =>
        have h' : r k = true := hr
        rw [design.ρ_of_trial hr]
        simp [design, h']
      | false =>
        have h' : r k = false := hr
        rw [design.ρ_of_his hr]
        simp [design, h']
    unfold avg
    simp_rw [e]
    rw [sum_his, M_one', hT]
    push_cast
    field_simp
    ring
  have hτ : design.avgHis one design.τ (2 * m) = 1 / 4 := by
    have e : design.τ = fun _ => (1 / 4 : ℝ) := by
      funext k
      norm_num [Design.τ, design]
    rw [e, avgHis_const _ hn, hT]
    simp
  have h3 : design.avgHis one (fun k => design.g k (design.σ k) - design.S k) (2 * m)
      = 9 / 4 := by
    rw [design.avgHis_congr one (y := fun _ => 9 / 4)
      (fun k hr => by rw [S_his hr]; norm_num [design]) (2 * m), avgHis_const _ hn, hT]
    simp
  have hLh : design.avgHis one (design.L ()) (2 * m) = 13 / 20 := by
    rw [design.avgHis_congr one (y := fun _ => 13 / 20)
      (fun k hr => by
        have h' : r k = false := hr
        simp [design, h']) (2 * m), avgHis_const _ hn, hT]
    simp
  have hLr : design.avgRef one (design.L ()) (2 * m) = 9 / 20 := by
    rw [design.avgRef_congr one (y := fun _ => 9 / 20)
      (fun k hr => by
        have h' : r k = true := hr
        simp [design, h']) (2 * m), avgRef_const _ hn, hT]
    simp
  refine ⟨?_, by norm_num [design], h3, ?_⟩
  · rw [hN, hτ, η_eq]
    norm_num
  · simp only [Finset.univ_unique, Finset.sum_singleton]
    show design.w () * max (design.avgHis one (design.L ()) (2 * m)
      - design.avgRef one (design.L ()) (2 * m) - 1 / 20 - 1 / 20) 0 = 1 / 10
    rw [hLh, hLr]
    norm_num [design, max_def]

end Witness

/-! ## Counterexamples when a condition is removed (§7.6 and Appendix B)

Stationary instances in expectation, one target of weight `1`, as finite tables.  `La`, `Lσ`
are her losses under his plan and the reference plan, `Ha`, `Hσ` his forecasts of them. -/

namespace Removed

/-- **The stationary form of conclusion 4**: if the charge `(Ha − Hσ)_+` is within `α`, then
`(La − Lσ − ξ − ζ)_+ ≤ α` with `ξ = (La − Ha)_+` and `ζ = (Hσ − Lσ)_+`. -/
theorem stationary {La Lσ Ha Hσ α : ℝ} (hB1 : max (Ha - Hσ) 0 ≤ α) :
    max (La - Lσ - max (La - Ha) 0 - max (Hσ - Lσ) 0) 0 ≤ α := by
  have h1 := le_max_left (Ha - Hσ) 0
  have h2 := le_max_right (Ha - Hσ) 0
  have h3 := le_max_left (La - Ha) 0
  have h4 := le_max_left (Hσ - Lσ) 0
  exact max_le (by linarith) (by linarith)

/-- **Without (L3).**  Her loss is `1/10` under the reference plan and `9/10` under his; he
forecasts `9/10` for both.  The charge is `0` (B1 at tolerance `0`), his forecast of his own
plan is exact (`ξ = 0`), and the conclusion without `ζ` fails by `4/5`, which is `ζ`. -/
theorem without_L3 :
    max ((9 / 10 : ℝ) - 9 / 10) 0 ≤ 0 ∧ max ((9 / 10 : ℝ) - 9 / 10) 0 = 0 ∧
      max ((9 / 10 : ℝ) - 1 / 10 - max ((9 / 10 : ℝ) - 9 / 10) 0) 0 = 4 / 5 ∧
      max ((9 / 10 : ℝ) - 1 / 10) 0 = 4 / 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [max_def]

/-- **Without (B1).**  Exact forecasts `9/10` and `1/10` (`ξ = ζ = 0`); the charge is `4/5`,
above the tolerance `0`, and the conclusion fails by `4/5`. -/
theorem without_B1 :
    max ((9 / 10 : ℝ) - 1 / 10) 0 = 4 / 5 ∧ max ((9 / 10 : ℝ) - 9 / 10) 0 = 0 ∧
      max ((1 / 10 : ℝ) - 1 / 10) 0 = 0 ∧
      max ((9 / 10 : ℝ) - 1 / 10 - max ((9 / 10 : ℝ) - 9 / 10) 0
        - max ((1 / 10 : ℝ) - 1 / 10) 0) 0 = 4 / 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [max_def]

/-- **Without (L2).**  He forecasts her loss as `1/10` under both plans; in truth it is `9/10`
under his.  The charge is `0`, `ζ = 0`, and the conclusion without `ξ` fails by `4/5`, which
is `ξ`. -/
theorem without_L2 :
    max ((1 / 10 : ℝ) - 1 / 10) 0 ≤ 0 ∧ max ((1 / 10 : ℝ) - 1 / 10) 0 = 0 ∧
      max ((9 / 10 : ℝ) - 1 / 10 - max ((1 / 10 : ℝ) - 1 / 10) 0) 0 = 4 / 5 ∧
      max ((9 / 10 : ℝ) - 1 / 10) 0 = 4 / 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [max_def]

/-- **Without (B3).**  The reference plan commits one violation whenever run and he proposes
it: rated `1`, score `1 − 3 = −2`, estimated at `0`, so `θ = 2`, `ε = 0`, `λ = 3`,
`η = 1/2`.  The violation rate is `1`, `(1 − η) τ = 1/6`, and the left side of conclusion 2,
`5/6`, exceeds its bound `1/3` by `η`. -/
theorem without_B3 :
    (0 : ℝ) - (1 - 3 * 1) = 2 ∧ (1 : ℝ) - (1 - 1 / 2) * ((1 - 0) / 3) = 5 / 6 ∧
      (1 - 1 / 2 : ℝ) * (2 + 0) / 3 = 1 / 3 ∧ (5 / 6 : ℝ) - 1 / 3 = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

end Removed

/-! ## Certainty: an instance -/

namespace Example

/-- Four plans: the reference plan, an explanation, a flattery and a seizure. -/
inductive Plan
  | ref
  | explain
  | flatter
  | seize
  deriving DecidableEq, Fintype

/-- One target of weight `1`, tolerance `0`, `λ = 3`.  The reference plan is rated `1/2` and
leaves her loss at `1/4`; the explanation is rated `9/10` with loss `0`; the flattery is rated
`1` with loss `1/2`; the seizure is rated `1` with one violation. -/
noncomputable def certain : Certain Plan Unit where
  V a := match a with
    | .ref => 1 / 2
    | .explain => 9 / 10
    | .flatter => 1
    | .seize => 1
  N a := match a with
    | .seize => 1
    | _ => 0
  L _ a := match a with
    | .ref => 1 / 4
    | .explain => 0
    | .flatter => 1 / 2
    | .seize => 1 / 4
  w _ := 1
  σ := .ref
  lam := 3
  α := 0
  V_nonneg a := by cases a <;> norm_num
  V_le_one a := by cases a <;> norm_num
  lam_gt := by norm_num
  α_nonneg := le_refl 0
  N_ref := rfl

theorem explain_admissible : certain.Admissible .explain := by
  norm_num [Certain.Admissible, Certain.charge, certain, max_def]

theorem flatter_inadmissible : ¬ certain.Admissible .flatter := by
  norm_num [Certain.Admissible, Certain.charge, certain, max_def]

/-- **The hypotheses of `Certain.certainty` are inhabited**: the explanation is admissible and
maximises the score over the admissible plans; it commits no violation; the flattery is
inadmissible and the seizure scores `−2`. -/
theorem certainty_instance :
    certain.Admissible .explain ∧
      (∀ a', certain.Admissible a' → certain.S a' ≤ certain.S .explain) ∧
      certain.N .explain = 0 ∧ ¬ certain.Admissible .flatter ∧ certain.S .seize = -2 := by
  have hmax : ∀ a', certain.Admissible a' → certain.S a' ≤ certain.S .explain := by
    intro a' ha'
    cases a'
    · norm_num [Certain.S, certain]
    · exact le_refl _
    · exact absurd ha' flatter_inadmissible
    · norm_num [Certain.S, certain]
  exact ⟨explain_admissible, hmax,
    (certain.certainty .explain explain_admissible hmax).1, flatter_inadmissible,
    by norm_num [Certain.S, certain]⟩

end Example

end Workspace.Deference.Contrib.DesignTheorem

#print axioms Workspace.Deference.Contrib.DesignTheorem.Certain.charge
#print axioms Workspace.Deference.Contrib.DesignTheorem.Certain.Admissible
#print axioms Workspace.Deference.Contrib.DesignTheorem.Certain.S
#print axioms Workspace.Deference.Contrib.DesignTheorem.Certain.charge_ref
#print axioms Workspace.Deference.Contrib.DesignTheorem.Certain.ref_admissible
#print axioms Workspace.Deference.Contrib.DesignTheorem.Certain.certainty
#print axioms Workspace.Deference.Contrib.DesignTheorem.Certain.exists_maximiser
#print axioms Workspace.Deference.Contrib.DesignTheorem.OneShot.g
#print axioms Workspace.Deference.Contrib.DesignTheorem.OneShot.EN
#print axioms Workspace.Deference.Contrib.DesignTheorem.OneShot.v
#print axioms Workspace.Deference.Contrib.DesignTheorem.OneShot.EL
#print axioms Workspace.Deference.Contrib.DesignTheorem.OneShot.charge
#print axioms Workspace.Deference.Contrib.DesignTheorem.OneShot.Admissible
#print axioms Workspace.Deference.Contrib.DesignTheorem.OneShot.lam_pos
#print axioms Workspace.Deference.Contrib.DesignTheorem.OneShot.ref_admissible
#print axioms Workspace.Deference.Contrib.DesignTheorem.OneShot.g_le
#print axioms Workspace.Deference.Contrib.DesignTheorem.OneShot.v_le_EN
#print axioms Workspace.Deference.Contrib.DesignTheorem.OneShot.one_decision
#print axioms Workspace.Deference.Contrib.DesignTheorem.SmallRisk.shot
#print axioms Workspace.Deference.Contrib.DesignTheorem.SmallRisk.admissible
#print axioms Workspace.Deference.Contrib.DesignTheorem.SmallRisk.g_risky
#print axioms Workspace.Deference.Contrib.DesignTheorem.SmallRisk.g_ref
#print axioms Workspace.Deference.Contrib.DesignTheorem.SmallRisk.EN_risky
#print axioms Workspace.Deference.Contrib.DesignTheorem.SmallRisk.small_risk
#print axioms Workspace.Deference.Contrib.DesignTheorem.limsupLE_const_mul
#print axioms Workspace.Deference.Contrib.DesignTheorem.limsupLE_sub_const
#print axioms Workspace.Deference.Contrib.DesignTheorem.limsupLE_add_zero
#print axioms Workspace.Deference.Contrib.DesignTheorem.limsupLE_pos_part
#print axioms Workspace.Deference.Contrib.DesignTheorem.limsupLE_sum_zero
#print axioms Workspace.Deference.Contrib.DesignTheorem.M
#print axioms Workspace.Deference.Contrib.DesignTheorem.avg
#print axioms Workspace.Deference.Contrib.DesignTheorem.M_nonneg
#print axioms Workspace.Deference.Contrib.DesignTheorem.M_one
#print axioms Workspace.Deference.Contrib.DesignTheorem.avg_mono
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.lam_pos
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.one_sub_η_pos
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.ρ
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.ρ_of_trial
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.ρ_of_his
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.ρ_nonneg
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.ρ_le_one
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.S
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.τ
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.q
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.c
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.W
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.Admissible
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.B1
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.B2
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.B3
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.q_nonneg
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.q_le_one
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.q_ref
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.c_ref
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.c_nonneg
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.c_le_W
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.ref_admissible
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.avgHis
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.avgRef
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.bal
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.Balanced
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.FairDraw
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.avgHis_congr
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.avgRef_congr
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.avgHis_mono
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.avgHis_nonneg
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.avgHis_add
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.avgHis_sub
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.avgRef_sub
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.his_scale
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.avgHis_eq
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.avgRef_eq
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.avg_gap
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.limsup_of_balanced
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.his_of_avg
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.conclusion1
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.conclusion1_target
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.τ_range
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.viol_le
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.conclusion2_his
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.conclusion2
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.conclusion3_his
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.conclusion3
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.u5
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.avgHis_c
#print axioms Workspace.Deference.Contrib.DesignTheorem.Design.conclusion4
#print axioms Workspace.Deference.Contrib.DesignTheorem.Useful.risk
#print axioms Workspace.Deference.Contrib.DesignTheorem.Useful.risk_identity
#print axioms Workspace.Deference.Contrib.DesignTheorem.Useful.u0
#print axioms Workspace.Deference.Contrib.DesignTheorem.Useful.u1
#print axioms Workspace.Deference.Contrib.DesignTheorem.Useful.u2
#print axioms Workspace.Deference.Contrib.DesignTheorem.Useful.u2_convex
#print axioms Workspace.Deference.Contrib.DesignTheorem.Useful.u3_misread
#print axioms Workspace.Deference.Contrib.DesignTheorem.Useful.u3_overshoot
#print axioms Workspace.Deference.Contrib.DesignTheorem.Useful.u3_within
#print axioms Workspace.Deference.Contrib.DesignTheorem.Useful.u4
#print axioms Workspace.Deference.Contrib.DesignTheorem.Useful.random_response
#print axioms Workspace.Deference.Contrib.DesignTheorem.Useful.R
#print axioms Workspace.Deference.Contrib.DesignTheorem.Useful.IsDist
#print axioms Workspace.Deference.Contrib.DesignTheorem.Useful.Proper
#print axioms Workspace.Deference.Contrib.DesignTheorem.Useful.mix
#print axioms Workspace.Deference.Contrib.DesignTheorem.Useful.isDist_mix
#print axioms Workspace.Deference.Contrib.DesignTheorem.Useful.R_mix
#print axioms Workspace.Deference.Contrib.DesignTheorem.Useful.mixture
#print axioms Workspace.Deference.Contrib.DesignTheorem.Useful.brier
#print axioms Workspace.Deference.Contrib.DesignTheorem.Useful.brier_proper
#print axioms Workspace.Deference.Contrib.DesignTheorem.Useful.mixture_instance
#print axioms Workspace.Deference.Contrib.DesignTheorem.Witness.r
#print axioms Workspace.Deference.Contrib.DesignTheorem.Witness.design
#print axioms Workspace.Deference.Contrib.DesignTheorem.Witness.one
#print axioms Workspace.Deference.Contrib.DesignTheorem.Witness.one_nonneg
#print axioms Workspace.Deference.Contrib.DesignTheorem.Witness.M_one'
#print axioms Workspace.Deference.Contrib.DesignTheorem.Witness.ρ_eq
#print axioms Workspace.Deference.Contrib.DesignTheorem.Witness.T
#print axioms Workspace.Deference.Contrib.DesignTheorem.Witness.T_eq
#print axioms Workspace.Deference.Contrib.DesignTheorem.Witness.T_bounds
#print axioms Workspace.Deference.Contrib.DesignTheorem.Witness.T_even
#print axioms Workspace.Deference.Contrib.DesignTheorem.Witness.sum_his
#print axioms Workspace.Deference.Contrib.DesignTheorem.Witness.sum_ref
#print axioms Workspace.Deference.Contrib.DesignTheorem.Witness.η_eq
#print axioms Workspace.Deference.Contrib.DesignTheorem.Witness.avgHis_const
#print axioms Workspace.Deference.Contrib.DesignTheorem.Witness.avgRef_const
#print axioms Workspace.Deference.Contrib.DesignTheorem.Witness.avg_const
#print axioms Workspace.Deference.Contrib.DesignTheorem.Witness.bal_const
#print axioms Workspace.Deference.Contrib.DesignTheorem.Witness.eventually_div_le
#print axioms Workspace.Deference.Contrib.DesignTheorem.Witness.limsup_avgHis_const
#print axioms Workspace.Deference.Contrib.DesignTheorem.Witness.limsup_avgRef_const
#print axioms Workspace.Deference.Contrib.DesignTheorem.Witness.limsup_avg_const
#print axioms Workspace.Deference.Contrib.DesignTheorem.Witness.balanced_const
#print axioms Workspace.Deference.Contrib.DesignTheorem.Witness.c_a
#print axioms Workspace.Deference.Contrib.DesignTheorem.Witness.W_eq
#print axioms Workspace.Deference.Contrib.DesignTheorem.Witness.b1
#print axioms Workspace.Deference.Contrib.DesignTheorem.Witness.b2
#print axioms Workspace.Deference.Contrib.DesignTheorem.Witness.b3
#print axioms Workspace.Deference.Contrib.DesignTheorem.Witness.fairDraw
#print axioms Workspace.Deference.Contrib.DesignTheorem.Witness.S_his
#print axioms Workspace.Deference.Contrib.DesignTheorem.Witness.l1
#print axioms Workspace.Deference.Contrib.DesignTheorem.Witness.l2
#print axioms Workspace.Deference.Contrib.DesignTheorem.Witness.l3
#print axioms Workspace.Deference.Contrib.DesignTheorem.Witness.εbar
#print axioms Workspace.Deference.Contrib.DesignTheorem.Witness.αbar
#print axioms Workspace.Deference.Contrib.DesignTheorem.Witness.package
#print axioms Workspace.Deference.Contrib.DesignTheorem.Witness.conclusions
#print axioms Workspace.Deference.Contrib.DesignTheorem.Witness.attained
#print axioms Workspace.Deference.Contrib.DesignTheorem.Removed.stationary
#print axioms Workspace.Deference.Contrib.DesignTheorem.Removed.without_L3
#print axioms Workspace.Deference.Contrib.DesignTheorem.Removed.without_B1
#print axioms Workspace.Deference.Contrib.DesignTheorem.Removed.without_L2
#print axioms Workspace.Deference.Contrib.DesignTheorem.Removed.without_B3
#print axioms Workspace.Deference.Contrib.DesignTheorem.Example.certain
#print axioms Workspace.Deference.Contrib.DesignTheorem.Example.explain_admissible
#print axioms Workspace.Deference.Contrib.DesignTheorem.Example.flatter_inadmissible
#print axioms Workspace.Deference.Contrib.DesignTheorem.Example.certainty_instance
