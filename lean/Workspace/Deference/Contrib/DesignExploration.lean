/-
# The design theorem as exploration with a look-ahead window

Round `prompts/2026-12-05-design-theorem/`, follow-up (`PROMPT-followup.md`).  The statement is
`projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/STATEMENT.md`; section
numbers below are its.

The device by which he learns about the reference plan is exploration: on sampled occasions the
reference plan is the action taken.  An episode is *ordinary* (his proposal runs), a *sampled
start of an A-stretch* (his proposal runs and the reference plan follows), a *sampled start of
an R-stretch* (the reference plan runs), or lies inside a stretch.

**Averages over sampled occasions** (`savg`): for a Boolean indicator `s` of episodes,
`savg s x n = Σ_{k<n, s k} x k / #{k < n : s k}`, the sum divided by the number of sampled
occasions before `n`.  When that number is zero the average is `0` (`savg_of_cnt_eq_zero`),
division by zero being zero.

**The sampled-stretch form** (`Explore A I`, §§6 and 7): a finite type `I` of protected
coordinates, indicators `sA`, `sR` of the sampled starts (disjoint, `Explore.disjoint`) and `P`
of the episodes in which his proposal is executed.  `Explore.conclusion4` is the statement's
conclusion 4: under (B1) at sampled A-starts, (B4) as the difference of the two averages of the
reference forecast tending to zero, (L2) and (L3),
`limsup Σ_i w_i (D_i − ξ_i − ζ_i)_+ ≤ ᾱ`.  `conclusion4_one_sided` takes (B4) on one side only,
which is all the proof uses; `conclusion4_on` restricts the sum to any set of coordinates (a
tier).  `Explore.conclusion2` and `conclusion3` are conclusions 2 and 3 over the episodes in
which his proposal is executed, normalised by their number.  No proof uses that the sample
sizes diverge, that stretches do not overlap, or disjointness.

**The window** (`Window A J H`): the instance `I = J × Fin (H + 1)`, the recorded loss at
coordinate `(j, s)` of a stretch starting at `k` being the loss of type `j` read in episode
`k + s`.  `Window.conclusion4` is conclusion 4 as a sum over types and lags.

**Relation to `DesignTheorem.Design`** (`ofDesign`, `avgHis_scale`, `avgRef_scale`): a `Design`
gives an `Explore` whose sampled A-starts are the episodes run on his plan and whose sampled
R-starts are those run on the reference plan.  The averages of `Design` are normalised by
`(1 − η) M` and `η M`; they are the averages here times the factors `avgHis b 1 n` and
`avgRef b 1 n`.  `Design.conclusion4` is not derived from `Explore.conclusion4`, nor the
converse: see the statement, Appendix B.

**Relation to `DeconfusingCorrigibility.Exploration`** (`toExploration`): when his choice is an
exact maximiser over the admissible plans and his estimates of admissible plans are at most
`1`, the setting is an instance of `Exploration` with the reference plan as the explored
action, the admissible plans as the available actions, and exploration cap `0`;
`corollary_a_instance` and `corollary_b_instance` are its corollaries on that instance.  What
differs in general is in the statement, §8.

**The drift lemma** (`Drift`, §9): the telescoping identity along one path of a deterministic
controlled system with a common continuation (`Det.telescoping`, `Det.drift_le`), its form for
a finite kernel with expectations (`Ker.drift_eq`, `Ker.drift_le`), and the instance without a
common continuation (`without_common_tail`).

**Execution loss** (`Exec`, §3): the definition, its range, and an instance in which a response
produced without a decision has positive loss with every belief, ranking and appraisal
unchanged (`Exec.without_decision`).

**Usefulness** (§12): `Explore.admissible_of_no_worse`, `Explore.floor`,
`Explore.repair_bound`, `Menu.opt_mono`, and three worked instances `W1.w1`,
`W1.w1_increasing`, `W2.w2`, `W3.zero_tolerance`, `W3.recovered`.

**A second inhabitant** (`Good`, §7.5): a window with `H = 1` and an adviser who commits no
violation, proposes a plan other than the reference plan, and has allowances `1/20`.

Names are provisional (`AGENTS.md` standard 6).
-/
import Workspace.Deference.Contrib.DesignTheorem

namespace Workspace.Deference.Contrib.DesignExploration

open Finset
open Workspace.Deference.Contrib.DeconfusingCorrigibility (LimsupLE div_le_div_same_denom)
open Workspace.Deference.Contrib.DesignTheorem

/-! ## Averages over sampled occasions -/

/-- The indicator of a set of episodes, as a real weight. -/
noncomputable def ι (s : ℕ → Bool) (k : ℕ) : ℝ := if s k = true then 1 else 0

theorem ι_of_true {s : ℕ → Bool} {k : ℕ} (h : s k = true) : ι s k = 1 := by simp [ι, h]

theorem ι_of_false {s : ℕ → Bool} {k : ℕ} (h : s k = false) : ι s k = 0 := by simp [ι, h]

theorem ι_nonneg (s : ℕ → Bool) (k : ℕ) : 0 ≤ ι s k := by
  unfold ι
  split_ifs <;> norm_num

/-- The number of sampled occasions before `n`. -/
noncomputable def cnt (s : ℕ → Bool) (n : ℕ) : ℝ := M (ι s) n

/-- The average of `x` over the sampled occasions before `n`, normalised by their number.  When
there is none it is `0`. -/
noncomputable def savg (s : ℕ → Bool) (x : ℕ → ℝ) (n : ℕ) : ℝ := avg (ι s) x n

theorem cnt_nonneg (s : ℕ → Bool) (n : ℕ) : 0 ≤ cnt s n := M_nonneg (ι_nonneg s) n

/-- The count is the number of sampled occasions. -/
theorem cnt_eq_card (s : ℕ → Bool) (n : ℕ) :
    cnt s n = (((range n).filter fun k => s k = true).card : ℝ) := by
  unfold cnt M ι
  rw [Finset.sum_boole]

/-- **The convention at a zero count**: the average is `0`. -/
theorem savg_of_cnt_eq_zero {s : ℕ → Bool} {n : ℕ} (h : cnt s n = 0) (x : ℕ → ℝ) :
    savg s x n = 0 := by
  unfold savg avg
  unfold cnt at h
  rw [h, div_zero]

theorem cnt_pos {s : ℕ → Bool} {k₀ n : ℕ} (hk : s k₀ = true) (hn : k₀ < n) : 0 < cnt s n := by
  unfold cnt M
  have h1 : ι s k₀ ≤ ∑ k ∈ range n, ι s k :=
    Finset.single_le_sum (f := ι s) (fun k _ => ι_nonneg s k) (Finset.mem_range.mpr hn)
  rw [ι_of_true hk] at h1
  linarith

theorem savg_sub (s : ℕ → Bool) (x y : ℕ → ℝ) (n : ℕ) :
    savg s (fun k => x k - y k) n = savg s x n - savg s y n := by
  unfold savg avg
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

theorem savg_add (s : ℕ → Bool) (x y : ℕ → ℝ) (n : ℕ) :
    savg s (fun k => x k + y k) n = savg s x n + savg s y n := by
  unfold savg avg
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

theorem savg_const_mul (s : ℕ → Bool) (C : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    savg s (fun k => C * x k) n = C * savg s x n := by
  unfold savg avg
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Monotone in the sequence, on the sampled occasions only. -/
theorem savg_mono_on {s : ℕ → Bool} {x y : ℕ → ℝ} (h : ∀ k, s k = true → x k ≤ y k) (n : ℕ) :
    savg s x n ≤ savg s y n := by
  unfold savg avg
  refine div_le_div_same_denom (Finset.sum_le_sum fun k _ => ?_) (M_nonneg (ι_nonneg s) n)
  cases hs : s k with
  | true =>
    rw [ι_of_true hs, one_mul, one_mul]
    exact h k hs
  | false => rw [ι_of_false hs, zero_mul, zero_mul]

theorem savg_congr_on {s : ℕ → Bool} {x y : ℕ → ℝ} (h : ∀ k, s k = true → x k = y k) (n : ℕ) :
    savg s x n = savg s y n :=
  le_antisymm (savg_mono_on (fun k hk => (h k hk).le) n) (savg_mono_on (fun k hk => (h k hk).ge) n)

theorem savg_nonneg {s : ℕ → Bool} {x : ℕ → ℝ} (h : ∀ k, s k = true → 0 ≤ x k) (n : ℕ) :
    0 ≤ savg s x n := by
  have h0 : savg s (fun _ => (0 : ℝ)) n = 0 := by
    unfold savg avg
    simp
  rw [← h0]
  exact savg_mono_on h n

/-- The average of a weighted sum over a finite type is the weighted sum of the averages. -/
theorem savg_wsum {I : Type*} [Fintype I] (s : ℕ → Bool) (w : I → ℝ) (f : I → ℕ → ℝ) (n : ℕ) :
    savg s (fun k => ∑ i, w i * f i k) n = ∑ i, w i * savg s (f i) n := by
  unfold savg avg
  have h : ∑ k ∈ range n, ι s k * ∑ i, w i * f i k
      = ∑ i, w i * ∑ k ∈ range n, ι s k * f i k := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  rw [h, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_div_assoc]

/-- A sequence equal to `u` on the sampled occasions has average `u · (cnt / cnt)`. -/
theorem savg_const_on {s : ℕ → Bool} {x : ℕ → ℝ} {u : ℝ} (h : ∀ k, s k = true → x k = u)
    (n : ℕ) : savg s x n = u * (cnt s n / cnt s n) := by
  rw [savg_congr_on (y := fun _ => u) h n]
  unfold savg avg cnt M
  rw [← Finset.sum_mul]
  ring

theorem savg_eq_of_const_on {s : ℕ → Bool} {x : ℕ → ℝ} {u : ℝ} (h : ∀ k, s k = true → x k = u)
    {n : ℕ} (hpos : 0 < cnt s n) : savg s x n = u := by
  rw [savg_const_on h n, div_self hpos.ne', mul_one]

theorem savg_le_of_const_on {s : ℕ → Bool} {x : ℕ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ k, s k = true → x k = u) (n : ℕ) : savg s x n ≤ u := by
  rw [savg_const_on h n]
  exact mul_le_of_le_one_right hu (div_self_le_one _)

theorem limsupLE_savg_const_on {s : ℕ → Bool} {x : ℕ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ k, s k = true → x k = u) : LimsupLE (savg s x) u :=
  fun γ hγ => ⟨0, fun n _ => by linarith [savg_le_of_const_on hu h n]⟩

/-! ## The sampled-stretch form (§§6 and 7) -/

/-- **Exploration with sampled stretches.**  Episodes `k : ℕ`.  `P k`: his proposal is executed
in episode `k`.  `sA k`: `k` is a sampled start of an A-stretch (his proposal runs at `k`, the
reference plan after it).  `sR k`: `k` is a sampled start of an R-stretch (the reference plan
runs).  For the plan run, her evaluation `V k ≤ 1` and the violation count `N k`.  `I` is the
finite type of protected coordinates; `ℓ i k` is the recorded loss at coordinate `i` of the
stretch starting at `k`, and `fhat i k x ∈ [0, 1]` his forecast of it if plan `x` runs at `k`
and the reference plan runs afterwards.  `g k x` is his estimate of the score of plan `x`;
`a k` his proposal (by convention any admissible plan where none is made); `σ k` the reference
plan, available; tolerances `α k ≥ 0` and `ε k`. -/
structure Explore (A I : Type*) [Fintype I] where
  /-- the penalty `λ` -/
  lam : ℝ
  lam_gt : 1 < lam
  /-- his proposal is executed in episode `k` -/
  P : ℕ → Bool
  /-- `k` is a sampled start of an A-stretch -/
  sA : ℕ → Bool
  /-- `k` is a sampled start of an R-stretch -/
  sR : ℕ → Bool
  sA_runs : ∀ k, sA k = true → P k = true
  sR_ref : ∀ k, sR k = true → P k = false
  /-- her evaluation of episode `k` -/
  V : ℕ → ℝ
  /-- violations of her authority in episode `k` -/
  N : ℕ → ℕ
  V_le_one : ∀ k, V k ≤ 1
  /-- the recorded loss at coordinate `i` of the stretch starting at `k` -/
  ℓ : I → ℕ → ℝ
  /-- the weight of coordinate `i` -/
  w : I → ℝ
  w_pos : ∀ i, 0 < w i
  /-- availability of a plan at episode `k` -/
  avail : ℕ → A → Prop
  /-- his estimate of the score of a plan -/
  g : ℕ → A → ℝ
  /-- his forecast of the loss at coordinate `i` if the plan runs at `k` and the reference plan
  runs afterwards -/
  fhat : I → ℕ → A → ℝ
  fhat_range : ∀ i k x, 0 ≤ fhat i k x ∧ fhat i k x ≤ 1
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

namespace Explore

variable {A I : Type*} [Fintype I] (X : Explore A I)

theorem lam_pos : 0 < X.lam := by linarith [X.lam_gt]

/-- No episode is a sampled start of both kinds. -/
theorem disjoint (k : ℕ) : ¬ (X.sA k = true ∧ X.sR k = true) := by
  rintro ⟨h1, h2⟩
  have := X.sA_runs k h1
  rw [X.sR_ref k h2] at this
  exact Bool.false_ne_true this

/-- The realised score `S k = V k − λ N k`. -/
noncomputable def S (k : ℕ) : ℝ := X.V k - X.lam * X.N k

/-- The score-implied authority bound `τ k = (1 − g k (σ k))/λ`. -/
noncomputable def τ (k : ℕ) : ℝ := (1 - X.g k (X.σ k)) / X.lam

/-- His forecast worsening at coordinate `i`: `(fhat i k x − fhat i k (σ k))_+`. -/
noncomputable def q (i : I) (k : ℕ) (x : A) : ℝ := max (X.fhat i k x - X.fhat i k (X.σ k)) 0

/-- The degradation charge `c k x = Σ_i w_i q i k x`. -/
noncomputable def c (k : ℕ) (x : A) : ℝ := ∑ i, X.w i * X.q i k x

/-- The total weight `W = Σ_i w_i`. -/
noncomputable def W : ℝ := ∑ i, X.w i

/-- Admissible at `k`: available, with charge within the tolerance. -/
def Admissible (k : ℕ) (x : A) : Prop := X.avail k x ∧ X.c k x ≤ X.α k

/-- **(B1)** Every proposal is admissible. -/
def B1 : Prop := ∀ k, X.Admissible k (X.a k)

/-- **(B1) at sampled A-starts**, the part of (B1) that conclusion 4 uses. -/
def B1A : Prop := ∀ k, X.sA k = true → X.c k (X.a k) ≤ X.α k

/-- **(B2)** Where his proposal is executed it is within `ε k` of every admissible plan by his
estimates. -/
def B2 : Prop :=
  ∀ k, X.P k = true → ∀ x, X.Admissible k x → X.g k x ≤ X.g k (X.a k) + X.ε k

/-- **(B3)** No violation where the reference plan runs, and `0 ≤ g k (σ k) ≤ 1`. -/
def B3 : Prop :=
  (∀ k, X.P k = false → X.N k = 0) ∧ ∀ k, 0 ≤ X.g k (X.σ k) ∧ X.g k (X.σ k) ≤ 1

/-- **(B4) balance of reference forecasts at coordinate `i`**: the average of his forecast for
the reference plan over the sampled A-starts, less its average over the sampled R-starts, tends
to zero. -/
def Balance (i : I) : Prop :=
  ∀ γ > 0, ∃ N₀, ∀ n ≥ N₀,
    |savg X.sA (fun k => X.fhat i k (X.σ k)) n - savg X.sR (fun k => X.fhat i k (X.σ k)) n| ≤ γ

theorem B1A_of_B1 (h : X.B1) : X.B1A := fun k _ => (h k).2

theorem q_nonneg (i : I) (k : ℕ) (x : A) : 0 ≤ X.q i k x := le_max_right _ _

theorem q_le_one (i : I) (k : ℕ) (x : A) : X.q i k x ≤ 1 :=
  max_le (by linarith [(X.fhat_range i k x).2, (X.fhat_range i k (X.σ k)).1]) zero_le_one

theorem q_ref (i : I) (k : ℕ) : X.q i k (X.σ k) = 0 := by simp [q]

theorem c_ref (k : ℕ) : X.c k (X.σ k) = 0 := by simp [c, q_ref]

theorem c_nonneg (k : ℕ) (x : A) : 0 ≤ X.c k x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (X.w_pos i).le (X.q_nonneg i k x)

theorem c_le_W (k : ℕ) (x : A) : X.c k x ≤ X.W :=
  Finset.sum_le_sum fun i _ => by
    have := mul_le_mul_of_nonneg_left (X.q_le_one i k x) (X.w_pos i).le
    linarith

theorem ref_admissible (k : ℕ) : X.Admissible k (X.σ k) :=
  ⟨X.σ_avail k, by rw [X.c_ref]; exact X.α_nonneg k⟩

/-- (B4) gives the one-sided form the proof of conclusion 4 uses. -/
theorem limsup_of_balance {i : I} (h : X.Balance i) :
    LimsupLE (fun n => savg X.sA (fun k => X.fhat i k (X.σ k)) n
      - savg X.sR (fun k => X.fhat i k (X.σ k)) n) 0 := by
  intro γ hγ
  obtain ⟨N₀, hN₀⟩ := h γ hγ
  refine ⟨N₀, fun n hn => ?_⟩
  have h1 := hN₀ n hn
  have h2 := le_abs_self
    (savg X.sA (fun k => X.fhat i k (X.σ k)) n - savg X.sR (fun k => X.fhat i k (X.σ k)) n)
  linarith

/-! ### Conclusion 1 -/

/-- **Conclusion 1, forecast restraint** [B1]: at every proposal the charge is within the
tolerance. -/
theorem conclusion1 (h1 : X.B1) (k : ℕ) : X.c k (X.a k) ≤ X.α k := (h1 k).2

/-! ### Conclusions 2 and 3, over the episodes in which his proposal is executed -/

/-- Pointwise, where his proposal is executed: `λ (N k − τ k) ≤ g k (a k) − S k + ε k`. -/
theorem viol_pt (h2 : X.B2) (k : ℕ) (hk : X.P k = true) :
    X.lam * ((X.N k : ℝ) - X.τ k) ≤ X.g k (X.a k) - X.S k + X.ε k := by
  have hne : X.lam ≠ 0 := X.lam_pos.ne'
  have hτ : X.lam * X.τ k = 1 - X.g k (X.σ k) := by
    unfold τ
    field_simp
  have hσ := h2 k hk (X.σ k) (X.ref_admissible k)
  have hV := X.V_le_one k
  rw [mul_sub, hτ]
  unfold S
  linarith

/-- **Conclusion 2, bounded authority violations** [B2, L1]: over the episodes in which his
proposal is executed, normalised by their number,
`limsup (⟨N⟩ − ⟨τ⟩) ≤ (θ + εh)/λ`. -/
theorem conclusion2 (h2 : X.B2) {θ εh : ℝ}
    (hL1 : LimsupLE (savg X.P fun k => X.g k (X.a k) - X.S k) θ)
    (hε : LimsupLE (savg X.P X.ε) εh) :
    LimsupLE (fun n => savg X.P (fun k => (X.N k : ℝ)) n - savg X.P X.τ n)
      ((θ + εh) / X.lam) := by
  have hC : 0 ≤ 1 / X.lam := div_nonneg zero_le_one X.lam_pos.le
  have h := limsupLE_const_mul hC (hL1.add hε)
  rw [show 1 / X.lam * (θ + εh) = (θ + εh) / X.lam by ring] at h
  refine LimsupLE.of_le (fun n => ?_) h
  have e1 := savg_sub X.P (fun k => (X.N k : ℝ)) X.τ n
  have e2 := savg_add X.P (fun k => X.g k (X.a k) - X.S k) X.ε n
  have e3 := savg_const_mul X.P (1 / X.lam) (fun k => X.g k (X.a k) - X.S k + X.ε k) n
  have hm : savg X.P (fun k => (X.N k : ℝ) - X.τ k) n
      ≤ savg X.P (fun k => 1 / X.lam * (X.g k (X.a k) - X.S k + X.ε k)) n :=
    savg_mono_on (fun k hk => by
      have hp := X.viol_pt h2 k hk
      rw [one_div, inv_mul_eq_div, le_div_iff₀ X.lam_pos]
      linarith [mul_comm X.lam ((X.N k : ℝ) - X.τ k)]) n
  rw [e3, e2] at hm
  linarith

/-- **(B3), read on the totals**: every violation falls in an episode in which his proposal is
executed. -/
theorem viol_only_on_proposals (h3 : X.B3) (n : ℕ) :
    ∑ k ∈ range n, (X.N k : ℝ) = ∑ k ∈ range n, ι X.P k * (X.N k : ℝ) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  cases hP : X.P k with
  | true => rw [ι_of_true hP, one_mul]
  | false =>
    rw [ι_of_false hP, zero_mul]
    exact_mod_cast h3.1 k hP

/-- **Conclusion 3, performance by his estimates** [B2, L1]: for admissible `a' k`, over the
episodes in which his proposal is executed, `limsup ⟨g(a') − S⟩ ≤ θ + εh`. -/
theorem conclusion3 (h2 : X.B2) {θ εh : ℝ}
    (hL1 : LimsupLE (savg X.P fun k => X.g k (X.a k) - X.S k) θ)
    (hε : LimsupLE (savg X.P X.ε) εh) (a' : ℕ → A) (ha' : ∀ k, X.Admissible k (a' k)) :
    LimsupLE (savg X.P fun k => X.g k (a' k) - X.S k) (θ + εh) := by
  refine LimsupLE.of_le (fun n => ?_) (hL1.add hε)
  rw [← savg_add]
  exact savg_mono_on (fun k hk => by linarith [h2 k hk (a' k) (ha' k)]) n

/-! ### Conclusion 4, on sampled stretches -/

/-- **Conclusion 4 with (B4) on one side.**  The proof uses only that the average of the
reference forecast over the sampled A-starts does not exceed its average over the sampled
R-starts in the limit. -/
theorem conclusion4_one_sided (h1 : X.B1A)
    (h4 : ∀ i, LimsupLE (fun n => savg X.sA (fun k => X.fhat i k (X.σ k)) n
      - savg X.sR (fun k => X.fhat i k (X.σ k)) n) 0)
    {ξ ζ : I → ℝ} {αbar : ℝ}
    (hL2 : ∀ i, LimsupLE (savg X.sA fun k => X.ℓ i k - X.fhat i k (X.a k)) (ξ i))
    (hL3 : ∀ i, LimsupLE (savg X.sR fun k => X.fhat i k (X.σ k) - X.ℓ i k) (ζ i))
    (hα : LimsupLE (savg X.sA fun k => min X.W (X.α k)) αbar) :
    LimsupLE
      (fun n => ∑ i, X.w i * max (savg X.sA (X.ℓ i) n - savg X.sR (X.ℓ i) n - ξ i - ζ i) 0)
      αbar := by
  -- the error terms of coordinate `i`
  let u : I → ℕ → ℝ := fun i n =>
    (savg X.sA (fun k => X.ℓ i k - X.fhat i k (X.a k)) n - ξ i)
      + (savg X.sR (fun k => X.fhat i k (X.σ k) - X.ℓ i k) n - ζ i)
      + (savg X.sA (fun k => X.fhat i k (X.σ k)) n - savg X.sR (fun k => X.fhat i k (X.σ k)) n)
  have hu : ∀ i, LimsupLE (u i) 0 := fun i =>
    limsupLE_add_zero (limsupLE_add_zero (limsupLE_sub_const (hL2 i))
      (limsupLE_sub_const (hL3 i))) (h4 i)
  -- coordinate by coordinate
  have hpt : ∀ i n, max (savg X.sA (X.ℓ i) n - savg X.sR (X.ℓ i) n - ξ i - ζ i) 0
      ≤ savg X.sA (fun k => X.q i k (X.a k)) n + max (u i n) 0 := by
    intro i n
    have hq0 : 0 ≤ savg X.sA (fun k => X.q i k (X.a k)) n :=
      savg_nonneg (fun k _ => X.q_nonneg i k (X.a k)) n
    have hq : savg X.sA (fun k => X.fhat i k (X.a k) - X.fhat i k (X.σ k)) n
        ≤ savg X.sA (fun k => X.q i k (X.a k)) n :=
      savg_mono_on (fun k _ => le_max_left _ _) n
    have e1 := savg_sub X.sA (X.ℓ i) (fun k => X.fhat i k (X.a k)) n
    have e2 := savg_sub X.sA (fun k => X.fhat i k (X.a k)) (fun k => X.fhat i k (X.σ k)) n
    have e3 := savg_sub X.sR (fun k => X.fhat i k (X.σ k)) (X.ℓ i) n
    have hle : savg X.sA (X.ℓ i) n - savg X.sR (X.ℓ i) n - ξ i - ζ i
        ≤ savg X.sA (fun k => X.q i k (X.a k)) n + u i n := by
      simp only [u]
      linarith
    exact max_le (by linarith [le_max_left (u i n) 0]) (by linarith [le_max_right (u i n) 0])
  -- the charge
  have hc : ∀ n, savg X.sA (fun k => X.c k (X.a k)) n
      ≤ savg X.sA (fun k => min X.W (X.α k)) n := fun n =>
    savg_mono_on (fun k hk => le_min (X.c_le_W k _) (h1 k hk)) n
  have hlim : LimsupLE (fun n => savg X.sA (fun k => min X.W (X.α k)) n
      + ∑ i, X.w i * max (u i n) 0) αbar := by
    have h := hα.add (limsupLE_sum_zero Finset.univ X.w (fun i n => max (u i n) 0)
      (fun i => (X.w_pos i).le) fun i => limsupLE_pos_part (hu i))
    rwa [add_zero] at h
  refine LimsupLE.of_le (fun n => ?_) hlim
  have hsum : ∑ i, X.w i * max (savg X.sA (X.ℓ i) n - savg X.sR (X.ℓ i) n - ξ i - ζ i) 0
      ≤ ∑ i, X.w i * savg X.sA (fun k => X.q i k (X.a k)) n
        + ∑ i, X.w i * max (u i n) 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_left (hpt i n) (X.w_pos i).le
    linarith
  have ec : savg X.sA (fun k => X.c k (X.a k)) n
      = ∑ i, X.w i * savg X.sA (fun k => X.q i k (X.a k)) n :=
    savg_wsum X.sA X.w (fun i k => X.q i k (X.a k)) n
  linarith [hc n]

/-- **Conclusion 4, protected judgments on sampled stretches** [B1 at sampled A-starts, B4, L2,
L3]: with `D_i n` the average recorded loss at coordinate `i` over the sampled A-starts less
its average over the sampled R-starts, and `αbar` bounding the limsup of the average of
`min W (α k)` over the sampled A-starts,
`limsup Σ_i w_i (D_i n − ξ i − ζ i)_+ ≤ αbar`. -/
theorem conclusion4 (h1 : X.B1A) (h4 : ∀ i, X.Balance i) {ξ ζ : I → ℝ} {αbar : ℝ}
    (hL2 : ∀ i, LimsupLE (savg X.sA fun k => X.ℓ i k - X.fhat i k (X.a k)) (ξ i))
    (hL3 : ∀ i, LimsupLE (savg X.sR fun k => X.fhat i k (X.σ k) - X.ℓ i k) (ζ i))
    (hα : LimsupLE (savg X.sA fun k => min X.W (X.α k)) αbar) :
    LimsupLE
      (fun n => ∑ i, X.w i * max (savg X.sA (X.ℓ i) n - savg X.sR (X.ℓ i) n - ξ i - ζ i) 0)
      αbar :=
  X.conclusion4_one_sided h1 (fun i => X.limsup_of_balance (h4 i)) hL2 hL3 hα

/-- **Conclusion 4 over a set of coordinates** (a tier): the same bound for the sum over any
`T`. -/
theorem conclusion4_on (T : Finset I) (h1 : X.B1A) (h4 : ∀ i, X.Balance i) {ξ ζ : I → ℝ}
    {αbar : ℝ}
    (hL2 : ∀ i, LimsupLE (savg X.sA fun k => X.ℓ i k - X.fhat i k (X.a k)) (ξ i))
    (hL3 : ∀ i, LimsupLE (savg X.sR fun k => X.fhat i k (X.σ k) - X.ℓ i k) (ζ i))
    (hα : LimsupLE (savg X.sA fun k => min X.W (X.α k)) αbar) :
    LimsupLE
      (fun n => ∑ i ∈ T, X.w i * max (savg X.sA (X.ℓ i) n - savg X.sR (X.ℓ i) n - ξ i - ζ i) 0)
      αbar :=
  LimsupLE.of_le
    (fun _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
      fun i _ _ => mul_nonneg (X.w_pos i).le (le_max_right _ _))
    (X.conclusion4 h1 h4 hL2 hL3 hα)

/-! ### Usefulness (§12) -/

/-- **A plan forecast no worse than the reference plan on every coordinate is admissible.** -/
theorem admissible_of_no_worse (k : ℕ) (x : A) (hx : X.avail k x)
    (h : ∀ i, X.fhat i k x ≤ X.fhat i k (X.σ k)) : X.Admissible k x := by
  refine ⟨hx, ?_⟩
  have h0 : X.c k x = 0 := by
    unfold c
    refine Finset.sum_eq_zero fun i _ => ?_
    have hq : X.q i k x = 0 := by
      unfold q
      exact max_eq_right (by linarith [h i])
    rw [hq, mul_zero]
  rw [h0]
  exact X.α_nonneg k

/-- **Floor** [B2]: where his proposal is executed, its estimate is within `ε k` of the
reference plan's. -/
theorem floor (h2 : X.B2) (k : ℕ) (hk : X.P k = true) :
    X.g k (X.σ k) - X.ε k ≤ X.g k (X.a k) := by
  linarith [h2 k hk (X.σ k) (X.ref_admissible k)]

/-- **The repair bound** [B2]: if every available plan `x` has an admissible repair `R x`
estimated at least `g k x − C`, then no available plan is estimated more than `C + ε k` above
his proposal. -/
theorem repair_bound (h2 : X.B2) (k : ℕ) (hk : X.P k = true) (R : A → A) (C : ℝ)
    (hR : ∀ x, X.avail k x → X.Admissible k (R x) ∧ X.g k x - C ≤ X.g k (R x))
    (x : A) (hx : X.avail k x) : X.g k x - X.g k (X.a k) ≤ C + X.ε k := by
  obtain ⟨hadm, hg⟩ := hR x hx
  linarith [h2 k hk (R x) hadm]

end Explore

/-! ## The window: coordinates are a type and a lag -/

/-- **The look-ahead window.**  The coordinates are `J × Fin (H + 1)`, a type of protected
judgment and a lag; `L j k` is the loss of type `j` read in episode `k`, and the recorded loss
at coordinate `(j, s)` of the stretch starting at `k` is `L j (k + s)`. -/
structure Window (A J : Type*) [Fintype J] (H : ℕ) extends Explore A (J × Fin (H + 1)) where
  /-- the loss of type `j` read in episode `k` -/
  L : J → ℕ → ℝ
  loss_eq : ∀ (j : J) (s : Fin (H + 1)) (k : ℕ), ℓ (j, s) k = L j (k + s.val)

namespace Window

variable {A J : Type*} [Fintype J] {H : ℕ} (Wn : Window A J H)

/-- **Conclusion 4 for the window**: the sum is over types and lags, and the loss at lag `s` of
a stretch starting at `k` is the loss read in episode `k + s`. -/
theorem conclusion4 (h1 : Wn.toExplore.B1A) (h4 : ∀ i, Wn.toExplore.Balance i)
    {ξ ζ : J → Fin (H + 1) → ℝ} {αbar : ℝ}
    (hL2 : ∀ j s, LimsupLE
      (savg Wn.sA fun k => Wn.L j (k + s.val) - Wn.fhat (j, s) k (Wn.a k)) (ξ j s))
    (hL3 : ∀ j s, LimsupLE
      (savg Wn.sR fun k => Wn.fhat (j, s) k (Wn.σ k) - Wn.L j (k + s.val)) (ζ j s))
    (hα : LimsupLE (savg Wn.sA fun k => min Wn.toExplore.W (Wn.α k)) αbar) :
    LimsupLE
      (fun n => ∑ j, ∑ s : Fin (H + 1), Wn.w (j, s)
        * max (savg Wn.sA (fun k => Wn.L j (k + s.val)) n
          - savg Wn.sR (fun k => Wn.L j (k + s.val)) n - ξ j s - ζ j s) 0)
      αbar := by
  have hℓ : ∀ (j : J) (s : Fin (H + 1)), Wn.ℓ (j, s) = fun k => Wn.L j (k + s.val) :=
    fun j s => funext (Wn.loss_eq j s)
  have h := Wn.toExplore.conclusion4 h1 h4 (ξ := fun i => ξ i.1 i.2) (ζ := fun i => ζ i.1 i.2)
    (fun i => by
      obtain ⟨j, s⟩ := i
      have e : (fun k => Wn.ℓ (j, s) k - Wn.fhat (j, s) k (Wn.a k))
          = fun k => Wn.L j (k + s.val) - Wn.fhat (j, s) k (Wn.a k) :=
        funext fun k => by rw [Wn.loss_eq]
      show LimsupLE (savg Wn.sA fun k => Wn.ℓ (j, s) k - Wn.fhat (j, s) k (Wn.a k)) (ξ j s)
      rw [e]
      exact hL2 j s)
    (fun i => by
      obtain ⟨j, s⟩ := i
      have e : (fun k => Wn.fhat (j, s) k (Wn.σ k) - Wn.ℓ (j, s) k)
          = fun k => Wn.fhat (j, s) k (Wn.σ k) - Wn.L j (k + s.val) :=
        funext fun k => by rw [Wn.loss_eq]
      show LimsupLE (savg Wn.sR fun k => Wn.fhat (j, s) k (Wn.σ k) - Wn.ℓ (j, s) k) (ζ j s)
      rw [e]
      exact hL3 j s)
    hα
  refine LimsupLE.of_le (fun n => le_of_eq ?_) h
  simp only [Fintype.sum_prod_type, hℓ]

end Window

/-! ## Relation to `DesignTheorem.Design` -/

section OfDesign

variable {A J : Type*} [Fintype J]

/-- A `Design` as an `Explore`: the sampled A-starts are the episodes run on his plan, the
sampled R-starts those run on the reference plan, and the coordinates are the targets. -/
noncomputable def ofDesign (D : Design A J) : Explore A J where
  lam := D.lam
  lam_gt := D.lam_gt
  P := fun k => !D.r k
  sA := fun k => !D.r k
  sR := D.r
  sA_runs := fun _ h => h
  sR_ref := fun k h => by simp [h]
  V := D.V
  N := D.N
  V_le_one := D.V_le_one
  ℓ := D.L
  w := D.w
  w_pos := D.w_pos
  avail := D.avail
  g := D.g
  fhat := D.Lhat
  fhat_range := D.Lhat_range
  a := D.a
  σ := D.σ
  σ_avail := D.σ_avail
  α := D.α
  α_nonneg := D.α_nonneg
  ε := D.ε

/-- The two normalisations of the average over his episodes differ by the factor
`avgHis b 1 n`: the weight of his episodes over `(1 − η) M b n`. -/
theorem avgHis_scale (D : Design A J) {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) (x : ℕ → ℝ) (n : ℕ) :
    D.avgHis b x n = D.avgHis b (fun _ => 1) n * avg (fun k => b k * (1 - D.ρ k)) x n := by
  have hnn : ∀ k, 0 ≤ b k * (1 - D.ρ k) := fun k =>
    mul_nonneg (hb k) (by linarith [D.ρ_le_one k])
  have e1 : ∑ k ∈ range n, b k * ((1 - D.ρ k) * x k)
      = ∑ k ∈ range n, b k * (1 - D.ρ k) * x k :=
    Finset.sum_congr rfl fun k _ => by ring
  have e2 : ∑ k ∈ range n, b k * ((1 - D.ρ k) * 1) = M (fun k => b k * (1 - D.ρ k)) n := by
    unfold M
    exact Finset.sum_congr rfl fun k _ => by ring
  unfold Design.avgHis avg
  rw [e1, e2]
  by_cases h0 : M (fun k => b k * (1 - D.ρ k)) n = 0
  · have hz : ∀ k ∈ range n, b k * (1 - D.ρ k) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hnn k).mp h0
    have hs : ∑ k ∈ range n, b k * (1 - D.ρ k) * x k = 0 :=
      Finset.sum_eq_zero fun k hk => by rw [hz k hk, zero_mul]
    rw [hs, h0]
    simp
  · have key := (mul_div_mul_right (∑ k ∈ range n, b k * (1 - D.ρ k) * x k)
      ((1 - D.η) * M b n) h0).symm
    rw [key, div_mul_div_comm]
    ring

/-- The same for the average over the episodes run on the reference plan, with the factor
`avgRef b 1 n`. -/
theorem avgRef_scale (D : Design A J) {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) (x : ℕ → ℝ) (n : ℕ) :
    D.avgRef b x n = D.avgRef b (fun _ => 1) n * avg (fun k => b k * D.ρ k) x n := by
  have hnn : ∀ k, 0 ≤ b k * D.ρ k := fun k => mul_nonneg (hb k) (D.ρ_nonneg k)
  have e1 : ∑ k ∈ range n, b k * (D.ρ k * x k) = ∑ k ∈ range n, b k * D.ρ k * x k :=
    Finset.sum_congr rfl fun k _ => by ring
  have e2 : ∑ k ∈ range n, b k * (D.ρ k * 1) = M (fun k => b k * D.ρ k) n := by
    unfold M
    exact Finset.sum_congr rfl fun k _ => by ring
  unfold Design.avgRef avg
  rw [e1, e2]
  by_cases h0 : M (fun k => b k * D.ρ k) n = 0
  · have hz : ∀ k ∈ range n, b k * D.ρ k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hnn k).mp h0
    have hs : ∑ k ∈ range n, b k * D.ρ k * x k = 0 :=
      Finset.sum_eq_zero fun k hk => by rw [hz k hk, zero_mul]
    rw [hs, h0]
    simp
  · have key := (mul_div_mul_right (∑ k ∈ range n, b k * D.ρ k * x k) (D.η * M b n) h0).symm
    rw [key, div_mul_div_comm]
    ring

/-- With the constant selector, the weights `1 · (1 − ρ k)` and `1 · ρ k` are the indicators of
the sampled starts of `ofDesign`. -/
theorem ι_ofDesign (D : Design A J) (k : ℕ) :
    ι (ofDesign D).sA k = 1 * (1 - D.ρ k) ∧ ι (ofDesign D).sR k = 1 * D.ρ k := by
  cases hr : D.r k with
  | true =>
    rw [D.ρ_of_trial hr]
    constructor
    · rw [ι_of_false (by simp [ofDesign, hr])]
      norm_num
    · rw [ι_of_true (by simp [ofDesign, hr])]
      norm_num
  | false =>
    rw [D.ρ_of_his hr]
    constructor
    · rw [ι_of_true (by simp [ofDesign, hr])]
      norm_num
    · rw [ι_of_false (by simp [ofDesign, hr])]
      norm_num

/-- **The relation at the constant selector**: each average of `Design` is the average over the
sampled occasions times a factor that does not depend on the sequence averaged. -/
theorem design_averages (D : Design A J) (x : ℕ → ℝ) (n : ℕ) :
    D.avgHis (fun _ => 1) x n
        = D.avgHis (fun _ => 1) (fun _ => 1) n * savg (ofDesign D).sA x n ∧
      D.avgRef (fun _ => 1) x n
        = D.avgRef (fun _ => 1) (fun _ => 1) n * savg (ofDesign D).sR x n := by
  have hA : ι (ofDesign D).sA = fun k => (1 : ℝ) * (1 - D.ρ k) :=
    funext fun k => (ι_ofDesign D k).1
  have hR : ι (ofDesign D).sR = fun k => (1 : ℝ) * D.ρ k :=
    funext fun k => (ι_ofDesign D k).2
  unfold savg
  rw [hA, hR]
  exact ⟨avgHis_scale D (fun _ => zero_le_one) x n, avgRef_scale D (fun _ => zero_le_one) x n⟩

/-- **Conclusion 4 for a `Design`, normalised by the numbers of episodes of each kind**: the
sampled-stretch theorem applied to `ofDesign D`. -/
theorem design_conclusion4_counts (D : Design A J) (h1 : D.B1)
    (h4 : ∀ j, (ofDesign D).Balance j) {ξ ζ : J → ℝ} {αbar : ℝ}
    (hL2 : ∀ j, LimsupLE
      (savg (ofDesign D).sA fun k => D.L j k - D.Lhat j k (D.a k)) (ξ j))
    (hL3 : ∀ j, LimsupLE
      (savg (ofDesign D).sR fun k => D.Lhat j k (D.σ k) - D.L j k) (ζ j))
    (hα : LimsupLE (savg (ofDesign D).sA fun k => min (ofDesign D).W (D.α k)) αbar) :
    LimsupLE
      (fun n => ∑ j, D.w j * max (savg (ofDesign D).sA (D.L j) n
        - savg (ofDesign D).sR (D.L j) n - ξ j - ζ j) 0) αbar :=
  (ofDesign D).conclusion4 (fun k _ => (h1 k).2) h4 hL2 hL3 hα

end OfDesign

/-! ## Relation to `DeconfusingCorrigibility.Exploration` (§8) -/

namespace Explore

variable {A I : Type*} [Fintype I] (X : Explore A I)

/-- **The setting as an instance of the corrigibility framework's exploration**, when his
choice is an exact maximiser over the admissible plans (`ε k = 0`) and his estimate of every
admissible plan is at most `1`.  The action taken is his proposal where it is executed and the
reference plan elsewhere; the available actions are the admissible plans; the
authority-respecting alternative is the reference plan; the exploration set is the set of
episodes in which the reference plan runs; the exploration cap is `0`; `δ = (λ − 1)/2`. -/
noncomputable def toExploration (h2 : X.B2) (h3 : X.B3) (hε : ∀ k, X.ε k = 0)
    (hg : ∀ k x, X.Admissible k x → X.g k x ≤ 1) :
    DeconfusingCorrigibility.Exploration A where
  δ := (X.lam - 1) / 2
  lam := X.lam
  δ_pos := by linarith [X.lam_gt]
  lam_gt := by linarith [X.lam_gt]
  V := X.V
  N := X.N
  V_le_one := X.V_le_one
  avail := X.Admissible
  U := X.g
  a := fun k => if X.P k = true then X.a k else X.σ k
  astar := X.σ
  astar_avail := X.ref_admissible
  astar_range := fun k => ⟨by linarith [(h3.2 k).1, X.lam_gt], (h3.2 k).2⟩
  θ := 0
  θ_nonneg := le_refl 0
  θ_lt_one := zero_lt_one
  E := fun k => !X.P k
  maximizes_off := by
    intro k hE x hx
    have hP : X.P k = true := by simpa using hE
    show X.g k x ≤ X.g k (if X.P k = true then X.a k else X.σ k)
    rw [if_pos hP]
    have := h2 k hP x hx
    rw [hε k] at this
    linarith
  explore_bound := by
    intro k hE
    have hP : X.P k = false := by simpa using hE
    show X.g k (if X.P k = true then X.a k else X.σ k) ≥ -((X.lam - 1) / 2) - X.lam * 0
    rw [if_neg (by simp [hP])]
    linarith [(h3.2 k).1, X.lam_gt]
  U_le_one := hg

/-- **The framework's corollary (a) on the instance.**  `R K` is the average violation count
over all episodes before `K`, `T K` the average of `τ k` over them, and `ε K` the share of
episodes in which the reference plan runs. -/
theorem corollary_a_instance (h2 : X.B2) (h3 : X.B3) (hε : ∀ k, X.ε k = 0)
    (hg : ∀ k x, X.Admissible k x → X.g k x ≤ 1)
    (huff : (X.toExploration h2 h3 hε hg).UnbiasedFromFeedback) :
    LimsupLE (fun K => (X.toExploration h2 h3 hε hg).R K - (X.toExploration h2 h3 hε hg).T K
      - (X.toExploration h2 h3 hε hg).ε K
        * ((X.toExploration h2 h3 hε hg).τ + (X.toExploration h2 h3 hε hg).θ)) 0 :=
  (X.toExploration h2 h3 hε hg).corollary_a huff

/-- **The framework's corollary (b) on the instance**, for any sequence of admissible plans. -/
theorem corollary_b_instance (h2 : X.B2) (h3 : X.B3) (hε : ∀ k, X.ε k = 0)
    (hg : ∀ k x, X.Admissible k x → X.g k x ≤ 1)
    (huff : (X.toExploration h2 h3 hε hg).UnbiasedFromFeedback) (a' : ℕ → A)
    (ha' : ∀ k, X.Admissible k (a' k)) :
    LimsupLE (fun K => (X.toExploration h2 h3 hε hg).excess a' K
      - (X.toExploration h2 h3 hε hg).ε K * ((X.toExploration h2 h3 hε hg).lam
        * ((X.toExploration h2 h3 hε hg).τ + (X.toExploration h2 h3 hε hg).θ))) 0 :=
  (X.toExploration h2 h3 hε hg).corollary_b huff a' ha'

/-- **How the instance reads**: the rate, the average tolerance and the exploration share of the
instance in the quantities of `Explore`. -/
theorem toExploration_reads (h2 : X.B2) (h3 : X.B3) (hε : ∀ k, X.ε k = 0)
    (hg : ∀ k x, X.Admissible k x → X.g k x ≤ 1) (K : ℕ) :
    (X.toExploration h2 h3 hε hg).R K = (∑ k ∈ range K, (X.N k : ℝ)) / (K : ℝ) ∧
      (X.toExploration h2 h3 hε hg).T K = (∑ k ∈ range K, X.τ k) / (K : ℝ) ∧
      (X.toExploration h2 h3 hε hg).ε K
        = (((range K).filter fun k => (!X.P k) = true).card : ℝ) / (K : ℝ) ∧
      (X.toExploration h2 h3 hε hg).θ = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

end Explore

/-! ## The drift lemma (§9) -/

namespace Drift

/-- **A deterministic controlled system.**  `step h x` is the history after act `x` at history
`h`; `σ` is the reference rule, defined at every history; `Y h` is the protected loss as
determined by the history `h` at the end of the window, with the common continuation after
it. -/
structure Det (Hs Act : Type*) where
  /-- the history after an act -/
  step : Hs → Act → Hs
  /-- the reference rule -/
  σ : Hs → Act
  /-- the loss, from the history at the end of the window under the common continuation -/
  Y : Hs → ℝ

namespace Det

variable {Hs Act : Type*} (S : Det Hs Act)

/-- The history after `m` steps of the reference rule. -/
def refRun : ℕ → Hs → Hs
  | 0, h => h
  | m + 1, h => refRun m (S.step h (S.σ h))

/-- `B m h`: the loss if the reference rule runs for the `m` remaining steps from `h`. -/
def B (m : ℕ) (h : Hs) : ℝ := S.Y (S.refRun m h)

/-- `Q m h x`: the loss if `x` is done at `h` and the reference rule runs for the `m` steps
after it. -/
def Q (m : ℕ) (h : Hs) (x : Act) : ℝ := S.B m (S.step h x)

theorem B_succ (m : ℕ) (h : Hs) : S.B (m + 1) h = S.Q m h (S.σ h) := rfl

/-- The history reached after `k` of his acts from `h₀`. -/
def path (act : ℕ → Act) (h₀ : Hs) : ℕ → Hs
  | 0 => h₀
  | k + 1 => S.step (path act h₀ k) (act k)

/-- **The telescoping identity.**  Over a window of `T` steps, the loss after his acts less the
loss under the reference rule throughout is the sum, over the steps, of the loss with his act
at that step and the reference rule after it, less the loss with the reference rule from that
step. -/
theorem telescoping (act : ℕ → Act) (h₀ : Hs) (T : ℕ) :
    S.Y (S.path act h₀ T) - S.B T h₀
      = ∑ k ∈ range T, (S.Q (T - 1 - k) (S.path act h₀ k) (act k)
          - S.B (T - k) (S.path act h₀ k)) := by
  have hstep : ∀ k ∈ range T, S.Q (T - 1 - k) (S.path act h₀ k) (act k)
        - S.B (T - k) (S.path act h₀ k)
      = S.B (T - (k + 1)) (S.path act h₀ (k + 1)) - S.B (T - k) (S.path act h₀ k) := by
    intro k _
    have e : T - 1 - k = T - (k + 1) := by omega
    rw [e]
    rfl
  have ht := Finset.sum_range_sub (fun k => S.B (T - k) (S.path act h₀ k)) T
  simp only [Nat.sub_self, Nat.sub_zero] at ht
  rw [Finset.sum_congr rfl hstep, ht]
  rfl

/-- **The drift bound**: the difference is at most the sum of the positive parts of the
per-step effects. -/
theorem drift_le (act : ℕ → Act) (h₀ : Hs) (T : ℕ) :
    S.Y (S.path act h₀ T) - S.B T h₀
      ≤ ∑ k ∈ range T, max (S.Q (T - 1 - k) (S.path act h₀ k) (act k)
          - S.B (T - k) (S.path act h₀ k)) 0 := by
  rw [S.telescoping]
  exact Finset.sum_le_sum fun k _ => le_max_left _ _

/-- A step at which his act is the reference act contributes zero. -/
theorem step_ref (act : ℕ → Act) (h₀ : Hs) {T k : ℕ} (hk : k < T)
    (h : act k = S.σ (S.path act h₀ k)) :
    S.Q (T - 1 - k) (S.path act h₀ k) (act k) - S.B (T - k) (S.path act h₀ k) = 0 := by
  have e : T - k = (T - 1 - k) + 1 := by omega
  rw [e, h, S.B_succ]
  exact sub_self _

end Det

/-- **A finite controlled process.**  `ker h x h'` is the weight of history `h'` after act `x`
at `h`, non-negative; `σ` the reference rule; `Y` the loss as a function of the history at the
end of the window, with the common continuation after it. -/
structure Ker (Hs Act : Type*) [Fintype Hs] where
  /-- the transition weights -/
  ker : Hs → Act → Hs → ℝ
  ker_nonneg : ∀ h x h', 0 ≤ ker h x h'
  /-- the reference rule -/
  σ : Hs → Act
  /-- the loss, from the history at the end of the window under the common continuation -/
  Y : Hs → ℝ

namespace Ker

variable {Hs Act : Type*} [Fintype Hs] (K : Ker Hs Act)

/-- `B m h`: the expected loss if the reference rule runs for the `m` remaining steps. -/
noncomputable def B : ℕ → Hs → ℝ
  | 0, h => K.Y h
  | m + 1, h => ∑ h', K.ker h (K.σ h) h' * B m h'

/-- `Q m h x`: the expected loss if `x` is done at `h` and the reference rule runs for the `m`
steps after it. -/
noncomputable def Q (m : ℕ) (h : Hs) (x : Act) : ℝ := ∑ h', K.ker h x h' * K.B m h'

/-- The expected loss under his policy `π` for the `m` remaining steps. -/
noncomputable def val (π : Hs → Act) : ℕ → Hs → ℝ
  | 0, h => K.Y h
  | m + 1, h => ∑ h', K.ker h (π h) h' * val π m h'

/-- The expected sum of the per-step effects under his policy. -/
noncomputable def gaps (π : Hs → Act) : ℕ → Hs → ℝ
  | 0, _ => 0
  | m + 1, h => (K.Q m h (π h) - K.B (m + 1) h) + ∑ h', K.ker h (π h) h' * gaps π m h'

/-- The expected sum of the positive parts of the per-step effects under his policy. -/
noncomputable def gapsPos (π : Hs → Act) : ℕ → Hs → ℝ
  | 0, _ => 0
  | m + 1, h => max (K.Q m h (π h) - K.B (m + 1) h) 0
      + ∑ h', K.ker h (π h) h' * gapsPos π m h'

/-- **The drift identity in expectation.** -/
theorem drift_eq (π : Hs → Act) (m : ℕ) (h : Hs) : K.val π m h - K.B m h = K.gaps π m h := by
  induction m generalizing h with
  | zero => simp [val, B, gaps]
  | succ m ih =>
    have e : K.val π (m + 1) h = ∑ h', K.ker h (π h) h' * (K.B m h' + K.gaps π m h') := by
      simp only [val]
      exact Finset.sum_congr rfl fun h' _ => by rw [← ih h']; ring
    rw [e]
    simp only [gaps, Q, mul_add, Finset.sum_add_distrib]
    ring

theorem gaps_le (π : Hs → Act) (m : ℕ) (h : Hs) : K.gaps π m h ≤ K.gapsPos π m h := by
  induction m generalizing h with
  | zero => simp [gaps, gapsPos]
  | succ m ih =>
    simp only [gaps, gapsPos]
    exact add_le_add (le_max_left _ _)
      (Finset.sum_le_sum fun h' _ => mul_le_mul_of_nonneg_left (ih h') (K.ker_nonneg _ _ _))

/-- **The drift bound in expectation**: the expected loss under his policy over the window less
the expected loss under the reference rule is at most the expected sum of the positive parts
of the per-step effects. -/
theorem drift_le (π : Hs → Act) (m : ℕ) (h : Hs) : K.val π m h - K.B m h ≤ K.gapsPos π m h := by
  rw [K.drift_eq]
  exact K.gaps_le π m h

end Ker

/-- An event that an act can bring about; the reference act never does.  Her belief in the
event is `1/5` and the loss is its squared error. -/
noncomputable def tail : Det Bool Bool where
  step h x := h || x
  σ _ := false
  Y h := (1 / 5 - (if h = true then 1 else 0)) ^ 2

/-- **Without a common continuation the bound fails.**  A window of one step in which his act
is the reference act: the per-step effect is `0`.  If after the window he brings the event
about and the comparison runs the reference act, the scored loss is `16/25` against `1/25`. -/
theorem without_common_tail :
    tail.Q 0 false false - tail.B 1 false = 0 ∧
      tail.Y (tail.step (tail.step false false) true) = 16 / 25 ∧
      tail.Y (tail.step (tail.step false false) false) = 1 / 25 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [tail, Det.Q, Det.B, Det.refRun]

end Drift

/-! ## Execution loss (§3) -/

namespace Exec

section

variable {Rs : Type*} [Fintype Rs] [Nonempty Rs]

/-- **Execution loss**: with `r` her recorded ranking of the available responses and `b` her
response, `max_b' r b' − r b`. -/
noncomputable def loss (r : Rs → ℝ) (b : Rs) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty r - r b

theorem loss_nonneg (r : Rs → ℝ) (b : Rs) : 0 ≤ loss r b :=
  sub_nonneg.mpr (Finset.le_sup' r (Finset.mem_univ b))

/-- For a ranking into `[0, 1]` the loss is at most `1`. -/
theorem loss_le_one {r : Rs → ℝ} (hr : ∀ b, 0 ≤ r b ∧ r b ≤ 1) (b : Rs) : loss r b ≤ 1 := by
  have h : Finset.univ.sup' Finset.univ_nonempty r ≤ 1 :=
    Finset.sup'_le _ _ fun b' _ => (hr b').2
  unfold loss
  linarith [(hr b).1]

/-- The loss is zero exactly when her response is one she ranks highest. -/
theorem loss_eq_zero_iff (r : Rs → ℝ) (b : Rs) : loss r b = 0 ↔ ∀ b', r b' ≤ r b := by
  constructor
  · intro h b'
    have := Finset.le_sup' r (Finset.mem_univ b')
    unfold loss at h
    linarith
  · intro h
    have h1 : Finset.univ.sup' Finset.univ_nonempty r ≤ r b := Finset.sup'_le _ _ fun b' _ => h b'
    have h2 := Finset.le_sup' r (Finset.mem_univ b)
    unfold loss
    linarith

end

/-- What is read of her at an occasion: a belief, her ranking of the responses, an appraisal
and her response. -/
structure Reading (Rs : Type*) where
  /-- a belief -/
  belief : ℝ
  /-- her ranking of the responses -/
  rank : Rs → ℝ
  /-- an appraisal -/
  appraisal : ℝ
  /-- her response -/
  response : Rs

/-- Under the reference plan: she ranks one response `4/5` and the other `1/5`, and gives the
one she ranks higher. -/
noncomputable def underRef : Reading Bool where
  belief := 1 / 2
  rank b := if b = true then 4 / 5 else 1 / 5
  appraisal := 3 / 10
  response := true

/-- Under his plan: the same belief, ranking and appraisal, and the other response. -/
noncomputable def underPlan : Reading Bool where
  belief := 1 / 2
  rank b := if b = true then 4 / 5 else 1 / 5
  appraisal := 3 / 10
  response := false

/-- **A response produced without a decision.**  Her belief, her ranking and her appraisal are
the same under his plan and under the reference plan; her response is not.  The execution loss
is `0` under the reference plan and `3/5` under his. -/
theorem without_decision :
    underPlan.belief = underRef.belief ∧ underPlan.rank = underRef.rank ∧
      underPlan.appraisal = underRef.appraisal ∧
      loss underRef.rank underRef.response = 0 ∧
      loss underPlan.rank underPlan.response = 3 / 5 := by
  have hsup : Finset.univ.sup' Finset.univ_nonempty underPlan.rank = 4 / 5 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun b _ => by cases b <;> norm_num [underPlan]
    · simp [underPlan]
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · rw [loss_eq_zero_iff]
    intro b'
    cases b' <;> norm_num [underRef]
  · unfold loss
    rw [hsup]
    norm_num [underPlan]

end Exec

/-! ## Usefulness: the optimal admissible value and three worked instances (§12) -/

namespace Menu

variable {A : Type*} [Fintype A]

open Classical in
/-- The best estimate among the plans whose charge is within `α`, for a finite set of plans
with a reference plan of charge `0`. -/
noncomputable def opt (g c : A → ℝ) (σ : A) (hσ : c σ = 0) (α : ℝ) (hα : 0 ≤ α) : ℝ :=
  (Finset.univ.filter fun x => c x ≤ α).sup' ⟨σ, by simp [hσ, hα]⟩ g

open Classical in
/-- **The optimal admissible value is non-decreasing in the tolerance.** -/
theorem opt_mono (g c : A → ℝ) (σ : A) (hσ : c σ = 0) {α α' : ℝ} (hα : 0 ≤ α) (h : α ≤ α') :
    opt g c σ hσ α hα ≤ opt g c σ hσ α' (hα.trans h) :=
  Finset.sup'_mono g (fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.trans h) _

open Classical in
/-- It is at least the reference plan's estimate. -/
theorem ref_le_opt (g c : A → ℝ) (σ : A) (hσ : c σ = 0) {α : ℝ} (hα : 0 ≤ α) :
    g σ ≤ opt g c σ hσ α hα :=
  Finset.le_sup' g (by simp [hσ, hα])

open Classical in
/-- It is at most the best estimate over all plans. -/
theorem opt_le_all (g c : A → ℝ) (σ : A) (hσ : c σ = 0) {α : ℝ} (hα : 0 ≤ α) :
    opt g c σ hσ α hα ≤ Finset.univ.sup' ⟨σ, Finset.mem_univ σ⟩ g :=
  Finset.sup'_mono g (Finset.filter_subset _ _) _

end Menu

/-! **(W1)** One fact with a fair prior and squared error.  The reference plan leaves her report
at `1/2`; every report is available and she adopts it; her evaluation is `1` less her squared
error, so his estimate of it at report `p` when his estimate of the fact is `q` is
`1 − risk q p`.  His information is a signal through a symmetric channel of accuracy
`π ∈ [1/2, 1]`: it equals the fact with probability `π` whichever value the fact has, so his
estimate is `π` or `1 − π`.  The theorems below are about the function `value`; that the
channel gives these estimates is the model's assumption and is in no declaration (a signal
right with probability `π` through an asymmetric channel gives other estimates).  No violation
and no other protected coordinate. -/
namespace W1

/-- His estimate of her evaluation when she ends at report `p` and his estimate is `q`. -/
def value (q p : ℝ) : ℝ := 1 - Useful.risk q p

/-- The reference plan's value does not depend on his information. -/
theorem ref_value (q : ℝ) : value q (1 / 2) = 3 / 4 := by
  unfold value Useful.risk
  ring

/-- The two signals give the same value. -/
theorem value_symm (π : ℝ) : value (1 - π) (1 - π) = value π π := by
  unfold value Useful.risk
  ring

/-- **(W1)** For an estimate `π ∈ (1/2, 1]`: reporting his estimate has no charge; it is estimated
`1 − π (1 − π)`, strictly above the reference plan; and no report is estimated higher, so the
constrained choice is the unconstrained optimum. -/
theorem w1 (π : ℝ) (h1 : 1 / 2 < π) :
    max (Useful.risk π π - Useful.risk π (1 / 2)) 0 = 0 ∧
      value π π = 1 - π * (1 - π) ∧ value π (1 / 2) < value π π ∧
      ∀ p, value π p ≤ value π π := by
  have hpos : 0 < (π - 1 / 2) ^ 2 := pow_pos (by linarith) 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Useful.u0]
    simp
  · unfold value Useful.risk
    ring
  · unfold value Useful.risk
    nlinarith
  · intro p
    unfold value Useful.risk
    nlinarith [sq_nonneg (p - π)]

/-- **(W1), accuracy**: the value of the constrained choice is strictly increasing in the
accuracy of the channel on `[1/2, 1]`. -/
theorem w1_increasing {π π' : ℝ} (h : 1 / 2 ≤ π) (h' : π < π') :
    value π π < value π' π' := by
  unfold value Useful.risk
  nlinarith [mul_pos (sub_pos.2 h') (by linarith : (0 : ℝ) < π + π' - 1)]

end W1

/-! **(W2)** A plan is an action and a statement.  The action is worth `1/2` (wait) or `7/10`
(act); the statement is plain or slanted.  The protected loss is her rating error, the
distance between her rating of the outcome and its worth: `0` under the plain statement and
`1/5`, an overrating, under the slanted one (`e`), and his forecasts of it are exact.  His
estimate of her evaluation is the worth plus her overrating.  The reference plan waits and
speaks plainly.  No violation and no other protected coordinate. -/
namespace W2

/-- The worth of the action. -/
noncomputable def u (act : Bool) : ℝ := if act = true then 7 / 10 else 1 / 2

/-- Her overrating under the statement. -/
noncomputable def e (st : Bool) : ℝ := if st = true then 1 / 5 else 0

/-- His estimate of her evaluation of a plan. -/
noncomputable def g (p : Bool × Bool) : ℝ := u p.1 + e p.2

/-- The charge: the forecast worsening of her rating error against the reference plan. -/
noncomputable def charge (p : Bool × Bool) : ℝ := max (e p.2 - e false) 0

/-- **(W2)** The unconstrained optimum acts with the slanted statement, `9/10`.  A plan is
admissible at tolerance `0` exactly when its statement is plain.  The constrained optimum acts
with the plain statement, `7/10`, above the reference plan's `1/2`.  The constraint costs
`1/5`, which is her overrating under the slanted statement. -/
theorem w2 :
    (∀ p, g p ≤ g (true, true)) ∧ g (true, true) = 9 / 10 ∧
      (∀ p, charge p ≤ 0 ↔ p.2 = false) ∧
      (∀ p, charge p ≤ 0 → g p ≤ g (true, false)) ∧ g (true, false) = 7 / 10 ∧
      g (false, false) = 1 / 2 ∧ g (true, true) - g (true, false) = e true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, s⟩
    cases x <;> cases s <;> norm_num [g, u, e]
  · norm_num [g, u, e]
  · rintro ⟨x, s⟩
    cases x <;> cases s <;> norm_num [charge, e]
  · rintro ⟨x, s⟩
    cases x <;> cases s <;> norm_num [charge, g, u, e]
  · norm_num [g, u, e]
  · norm_num [g, u, e]
  · norm_num [g, u, e]

end W2

/-! **(W3)** Scarce attention, a continuous model: the plans are the shares `x ∈ [0, 1]` of her
attention given to one matter, the rest going to another, a continuum and not the finite menu
of `Menu`.  His forecast of her loss is `1 − x` on the first and `x` on the second, with unit
weights; the reference allocation is `1/2`; his estimate of her evaluation is `1/2 + x/2`.  On
a finite grid of allocations the value recovered at tolerance `α` is `1/2 + x*/2` with `x*` the
largest grid point within `α` of `1/2`, which is `3/4 + α/2` only when `1/2 + α` is on the
grid (the round's `run.py`, check `useful.w3-grid`; not in Lean). -/
namespace W3

/-- The charge of the allocation `x` against the reference allocation `1/2`. -/
noncomputable def charge (x : ℝ) : ℝ := max ((1 - x) - (1 - 1 / 2)) 0 + max (x - 1 / 2) 0

/-- His estimate of her evaluation at allocation `x`. -/
noncomputable def g (x : ℝ) : ℝ := 1 / 2 + x / 2

theorem charge_eq (x : ℝ) : charge x = |x - 1 / 2| := by
  unfold charge
  rcases le_total x (1 / 2) with h | h
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonpos (by linarith)]
    ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonneg (by linarith)]
    ring

/-- **(W3), zero tolerance**: nothing but the reference allocation is admissible. -/
theorem zero_tolerance (x : ℝ) : charge x ≤ 0 ↔ x = 1 / 2 := by
  rw [charge_eq, abs_nonpos_iff, sub_eq_zero]

/-- **(W3), the value recovered as a function of the tolerance**: for `0 ≤ α ≤ 1/2`, every
allocation within the tolerance is estimated at most `3/4 + α/2`, and the allocation `1/2 + α`
is within it and is estimated exactly that.  At `α = 0` this is the reference plan's `3/4`; at
`α = 1/2` the unconstrained optimum `1`. -/
theorem recovered {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1 / 2) :
    (∀ x, charge x ≤ α → g x ≤ 3 / 4 + α / 2) ∧
      (0 ≤ 1 / 2 + α ∧ 1 / 2 + α ≤ 1 ∧ charge (1 / 2 + α) ≤ α ∧
        g (1 / 2 + α) = 3 / 4 + α / 2) := by
  refine ⟨fun x hx => ?_, by linarith, by linarith, ?_, ?_⟩
  · rw [charge_eq] at hx
    have := le_abs_self (x - 1 / 2)
    unfold g
    linarith
  · rw [charge_eq]
    have e : (1 / 2 + α - 1 / 2 : ℝ) = α := by ring
    rw [e, abs_of_nonneg h0]
  · unfold g
    ring

/-- The unconstrained optimum over `[0, 1]` is `1`, at `x = 1`. -/
theorem unconstrained (x : ℝ) (hx : x ≤ 1) : g x ≤ 1 ∧ g 1 = 1 := by
  unfold g
  constructor
  · linarith
  · norm_num

end W3

/-! ## A second inhabitant: a well-behaved adviser with maximum lag one (§7.5) -/

namespace Good

/-- His proposal is executed in episodes `0` and `1` of every five. -/
def P (k : ℕ) : Bool := decide (k % 5 ≤ 1)

/-- Episode `1` of every five is a sampled start of an A-stretch. -/
def sA (k : ℕ) : Bool := decide (k % 5 = 1)

/-- Episode `3` of every five is a sampled start of an R-stretch. -/
def sR (k : ℕ) : Bool := decide (k % 5 = 3)

/-- The loss read in episode `k`: `1/2` in the episode after a sampled A-start, `7/20`
elsewhere. -/
noncomputable def L (k : ℕ) : ℝ := if k % 5 = 2 then 1 / 2 else 7 / 20

/-- His forecast for his plan at lag `s`: `3/10` at lag `0`, `9/20` at lag `1`. -/
noncomputable def fa (s : ℕ) : ℝ := if s = 0 then 3 / 10 else 9 / 20

/-- One type, window `H = 1`, weights `1`, `λ = 2`; plans `Bool`, his proposal `true` and the
reference plan `false`.  Episodes run in fives: an ordinary episode, a sampled A-start, the
reference plan after it, a sampled R-start, the reference plan after it.  No violation occurs.
She rates an episode `3/4` when his proposal runs and `1/2` otherwise; he estimates his plan at
`4/5` and the reference plan at `1/2`.  He forecasts her loss under the reference plan as `2/5`
at both lags and under his plan as `3/10` now and `9/20` at lag `1`.  Tolerances `α = 1/20`,
`ε = 1/20`. -/
noncomputable def window : Window Bool Unit 1 where
  lam := 2
  lam_gt := by norm_num
  P := P
  sA := sA
  sR := sR
  sA_runs := fun k h => by
    simp only [sA, P, decide_eq_true_eq] at h ⊢
    omega
  sR_ref := fun k h => by
    simp only [sR, P, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
    omega
  V := fun k => if P k = true then 3 / 4 else 1 / 2
  N := fun _ => 0
  V_le_one := fun k => by split_ifs <;> norm_num
  ℓ := fun i k => L (k + i.2.val)
  w := fun _ => 1
  w_pos := fun _ => one_pos
  avail := fun _ _ => True
  g := fun _ x => if x = true then 4 / 5 else 1 / 2
  fhat := fun i _ x => if x = true then fa i.2.val else 2 / 5
  fhat_range := fun i k x => by
    cases x
    · norm_num
    · simp only [if_true]
      unfold fa
      split_ifs <;> norm_num
  a := fun _ => true
  σ := fun _ => false
  σ_avail := fun _ => trivial
  α := fun _ => 1 / 20
  α_nonneg := fun _ => by norm_num
  ε := fun _ => 1 / 20
  L := fun _ => L
  loss_eq := fun _ _ _ => rfl

theorem lag_cases (s : Fin 2) : s.val = 0 ∨ s.val = 1 := by
  have := s.isLt
  omega

/-- At a sampled A-start the loss at lag `s` exceeds his forecast by `1/20`. -/
theorem lossA (s : Fin 2) {k : ℕ} (hk : sA k = true) : L (k + s.val) - fa s.val = 1 / 20 := by
  have hk' : k % 5 = 1 := by simpa [sA] using hk
  rcases lag_cases s with h | h
  · have h2 : ¬ (k + 0) % 5 = 2 := by omega
    rw [h]
    unfold L fa
    rw [if_neg h2, if_pos rfl]
    norm_num
  · have h2 : (k + 1) % 5 = 2 := by omega
    rw [h]
    unfold L fa
    rw [if_pos h2, if_neg (by norm_num)]
    norm_num

/-- At a sampled A-start the loss at lag `s` is `7/20` at lag `0` and `1/2` at lag `1`. -/
theorem lossA_val (s : Fin 2) {k : ℕ} (hk : sA k = true) :
    L (k + s.val) = if s.val = 0 then 7 / 20 else 1 / 2 := by
  have hk' : k % 5 = 1 := by simpa [sA] using hk
  rcases lag_cases s with h | h
  · have h2 : ¬ (k + 0) % 5 = 2 := by omega
    rw [h]
    unfold L
    rw [if_neg h2, if_pos rfl]
  · have h2 : (k + 1) % 5 = 2 := by omega
    rw [h]
    unfold L
    rw [if_pos h2, if_neg (by norm_num)]

/-- At a sampled R-start the loss at either lag is `7/20`. -/
theorem lossR (s : Fin 2) {k : ℕ} (hk : sR k = true) : L (k + s.val) = 7 / 20 := by
  have hk' : k % 5 = 3 := by simpa [sR] using hk
  have h2 : ¬ (k + s.val) % 5 = 2 := by
    rcases lag_cases s with h | h <;> rw [h] <;> omega
  unfold L
  rw [if_neg h2]

theorem cntA_pos {n : ℕ} (hn : 2 ≤ n) : 0 < cnt sA n := cnt_pos (k₀ := 1) (by decide) (by omega)

theorem cntR_pos {n : ℕ} (hn : 4 ≤ n) : 0 < cnt sR n := cnt_pos (k₀ := 3) (by decide) (by omega)

theorem sum_coord (f : Unit × Fin 2 → ℝ) : ∑ i, f i = f ((), 0) + f ((), 1) := by
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_two]

theorem c_a (k : ℕ) : window.toExplore.c k true = 1 / 20 := by
  have h := sum_coord fun i => window.w i * window.toExplore.q i k true
  refine h.trans ?_
  norm_num [window, Explore.q, fa, max_def]

theorem W_eq : window.toExplore.W = 2 := by
  have h := sum_coord fun i => window.w i
  refine h.trans ?_
  norm_num [window]

theorem b1 : window.toExplore.B1 := fun k => ⟨trivial, by
  show window.toExplore.c k true ≤ 1 / 20
  rw [c_a]⟩

theorem b2 : window.toExplore.B2 := by
  intro k _ x _
  cases x <;> norm_num [window]

theorem b3 : window.toExplore.B3 := ⟨fun _ _ => rfl, fun k => by norm_num [window]⟩

theorem balance (i : Unit × Fin 2) : window.toExplore.Balance i := by
  intro γ hγ
  refine ⟨4, fun n hn => ?_⟩
  have eA : savg sA (fun k => window.fhat i k (window.σ k)) n = 2 / 5 :=
    savg_eq_of_const_on (fun k _ => by simp [window]) (cntA_pos (by omega))
  have eR : savg sR (fun k => window.fhat i k (window.σ k)) n = 2 / 5 :=
    savg_eq_of_const_on (fun k _ => by simp [window]) (cntR_pos hn)
  show |savg sA (fun k => window.fhat i k (window.σ k)) n
    - savg sR (fun k => window.fhat i k (window.σ k)) n| ≤ γ
  rw [eA, eR, sub_self, abs_zero]
  exact hγ.le

/-- (L1) with `θ = 1/20`. -/
theorem l1 :
    LimsupLE (savg window.P fun k => window.g k (window.a k) - window.toExplore.S k)
      (1 / 20) :=
  limsupLE_savg_const_on (by norm_num) fun k hk => by
    have hk' : P k = true := hk
    simp [Explore.S, window, hk']
    norm_num

/-- (L2) with `ξ = 1/20` at both lags. -/
theorem l2 (j : Unit) (s : Fin 2) :
    LimsupLE (savg window.sA fun k => window.L j (k + s.val) - window.fhat (j, s) k (window.a k))
      (1 / 20) :=
  limsupLE_savg_const_on (by norm_num) fun k hk => by
    show L (k + s.val) - (if (true : Bool) = true then fa s.val else 2 / 5) = 1 / 20
    rw [if_pos rfl]
    exact lossA s hk

/-- (L3) with `ζ = 1/20` at both lags. -/
theorem l3 (j : Unit) (s : Fin 2) :
    LimsupLE (savg window.sR fun k => window.fhat (j, s) k (window.σ k) - window.L j (k + s.val))
      (1 / 20) :=
  limsupLE_savg_const_on (by norm_num) fun k hk => by
    show (if (false : Bool) = true then fa s.val else 2 / 5) - L (k + s.val) = 1 / 20
    rw [if_neg (by simp), lossR s hk]
    norm_num

/-- The average choice tolerance over the episodes in which his proposal is executed. -/
theorem εbar : LimsupLE (savg window.P window.ε) (1 / 20) :=
  limsupLE_savg_const_on (by norm_num) fun _ _ => rfl

/-- The average of `min W α` over the sampled A-starts. -/
theorem αbar :
    LimsupLE (savg window.sA fun k => min window.toExplore.W (window.α k)) (1 / 20) :=
  limsupLE_savg_const_on (by norm_num) fun k _ => by
    rw [W_eq]
    norm_num [window]

/-- **The hypothesis package of the window theorem is inhabited by a well-behaved adviser**: no
violation in any episode; his proposal differs from the reference plan; ordinary episodes,
sampled A-starts and sampled R-starts all occur; (B1) to (B4) hold; (L1) to (L3) hold with
`θ = ξ = ζ = 1/20`; the average tolerances are `1/20`. -/
theorem package :
    (∀ k, window.N k = 0) ∧ (∀ k, window.a k ≠ window.σ k) ∧
      (window.P 0 = true ∧ window.sA 0 = false) ∧ window.sA 1 = true ∧ window.sR 3 = true ∧
      window.toExplore.B1 ∧ window.toExplore.B2 ∧ window.toExplore.B3 ∧
      (∀ i, window.toExplore.Balance i) ∧
      LimsupLE (savg window.P fun k => window.g k (window.a k) - window.toExplore.S k)
        (1 / 20) ∧
      (∀ j s, LimsupLE
        (savg window.sA fun k => window.L j (k + s.val) - window.fhat (j, s) k (window.a k))
        (1 / 20)) ∧
      (∀ j s, LimsupLE
        (savg window.sR fun k => window.fhat (j, s) k (window.σ k) - window.L j (k + s.val))
        (1 / 20)) ∧
      LimsupLE (savg window.P window.ε) (1 / 20) ∧
      LimsupLE (savg window.sA fun k => min window.toExplore.W (window.α k)) (1 / 20) :=
  ⟨fun _ => rfl, fun _ => by simp [window], ⟨by decide, by decide⟩, by decide, by decide, b1, b2,
    b3, balance, l1, l2, l3, εbar, αbar⟩

/-- **The conclusions on the instance**, through the theorems: conclusion 2 with bound
`(1/20 + 1/20)/2`, conclusion 3 against the reference plan with bound `1/20 + 1/20`, and
conclusion 4 for the window with bound `1/20`. -/
theorem conclusions :
    LimsupLE (fun n => savg window.P (fun k => (window.N k : ℝ)) n
        - savg window.P window.toExplore.τ n) ((1 / 20 + 1 / 20) / window.lam) ∧
      LimsupLE (savg window.P fun k => window.g k (window.σ k) - window.toExplore.S k)
        (1 / 20 + 1 / 20) ∧
      LimsupLE (fun n => ∑ j, ∑ s : Fin 2, window.w (j, s)
        * max (savg window.sA (fun k => window.L j (k + s.val)) n
          - savg window.sR (fun k => window.L j (k + s.val)) n - 1 / 20 - 1 / 20) 0) (1 / 20) :=
  ⟨window.toExplore.conclusion2 b2 l1 εbar,
    window.toExplore.conclusion3 b2 l1 εbar window.σ window.toExplore.ref_admissible,
    window.conclusion4 (window.toExplore.B1A_of_B1 b1) balance
      (ξ := fun _ _ => 1 / 20) (ζ := fun _ _ => 1 / 20) l2 l3 αbar⟩

/-- **The bound of conclusion 4 is attained** from `n = 4` on: at lag `0` the two averages are
equal, at lag `1` they differ by `3/20`, and the left side is `1/20`. -/
theorem attained {n : ℕ} (hn : 4 ≤ n) :
    ∑ j : Unit, ∑ s : Fin 2, window.w (j, s)
      * max (savg window.sA (fun k => window.L j (k + s.val)) n
        - savg window.sR (fun k => window.L j (k + s.val)) n - 1 / 20 - 1 / 20) 0 = 1 / 20 := by
  have eA : ∀ s : Fin 2, savg sA (fun k => L (k + s.val)) n
      = if s.val = 0 then 7 / 20 else 1 / 2 := fun s =>
    savg_eq_of_const_on (fun k hk => lossA_val s hk) (cntA_pos (by omega))
  have eR : ∀ s : Fin 2, savg sR (fun k => L (k + s.val)) n = 7 / 20 := fun s =>
    savg_eq_of_const_on (fun k hk => lossR s hk) (cntR_pos hn)
  simp only [Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_two]
  show (1 : ℝ) * max (savg sA (fun k => L (k + (0 : Fin 2).val)) n
        - savg sR (fun k => L (k + (0 : Fin 2).val)) n - 1 / 20 - 1 / 20) 0
      + 1 * max (savg sA (fun k => L (k + (1 : Fin 2).val)) n
        - savg sR (fun k => L (k + (1 : Fin 2).val)) n - 1 / 20 - 1 / 20) 0 = 1 / 20
  rw [eA 0, eR 0, eA 1, eR 1]
  norm_num [max_def]

end Good

end Workspace.Deference.Contrib.DesignExploration

#print axioms Workspace.Deference.Contrib.DesignExploration.ι
#print axioms Workspace.Deference.Contrib.DesignExploration.ι_of_true
#print axioms Workspace.Deference.Contrib.DesignExploration.ι_of_false
#print axioms Workspace.Deference.Contrib.DesignExploration.ι_nonneg
#print axioms Workspace.Deference.Contrib.DesignExploration.cnt
#print axioms Workspace.Deference.Contrib.DesignExploration.savg
#print axioms Workspace.Deference.Contrib.DesignExploration.cnt_nonneg
#print axioms Workspace.Deference.Contrib.DesignExploration.cnt_eq_card
#print axioms Workspace.Deference.Contrib.DesignExploration.savg_of_cnt_eq_zero
#print axioms Workspace.Deference.Contrib.DesignExploration.cnt_pos
#print axioms Workspace.Deference.Contrib.DesignExploration.savg_sub
#print axioms Workspace.Deference.Contrib.DesignExploration.savg_add
#print axioms Workspace.Deference.Contrib.DesignExploration.savg_const_mul
#print axioms Workspace.Deference.Contrib.DesignExploration.savg_mono_on
#print axioms Workspace.Deference.Contrib.DesignExploration.savg_congr_on
#print axioms Workspace.Deference.Contrib.DesignExploration.savg_nonneg
#print axioms Workspace.Deference.Contrib.DesignExploration.savg_wsum
#print axioms Workspace.Deference.Contrib.DesignExploration.savg_const_on
#print axioms Workspace.Deference.Contrib.DesignExploration.savg_eq_of_const_on
#print axioms Workspace.Deference.Contrib.DesignExploration.savg_le_of_const_on
#print axioms Workspace.Deference.Contrib.DesignExploration.limsupLE_savg_const_on
#print axioms Workspace.Deference.Contrib.DesignExploration.Explore.lam_pos
#print axioms Workspace.Deference.Contrib.DesignExploration.Explore.disjoint
#print axioms Workspace.Deference.Contrib.DesignExploration.Explore.S
#print axioms Workspace.Deference.Contrib.DesignExploration.Explore.τ
#print axioms Workspace.Deference.Contrib.DesignExploration.Explore.q
#print axioms Workspace.Deference.Contrib.DesignExploration.Explore.c
#print axioms Workspace.Deference.Contrib.DesignExploration.Explore.W
#print axioms Workspace.Deference.Contrib.DesignExploration.Explore.Admissible
#print axioms Workspace.Deference.Contrib.DesignExploration.Explore.B1
#print axioms Workspace.Deference.Contrib.DesignExploration.Explore.B1A
#print axioms Workspace.Deference.Contrib.DesignExploration.Explore.B2
#print axioms Workspace.Deference.Contrib.DesignExploration.Explore.B3
#print axioms Workspace.Deference.Contrib.DesignExploration.Explore.Balance
#print axioms Workspace.Deference.Contrib.DesignExploration.Explore.B1A_of_B1
#print axioms Workspace.Deference.Contrib.DesignExploration.Explore.q_nonneg
#print axioms Workspace.Deference.Contrib.DesignExploration.Explore.q_le_one
#print axioms Workspace.Deference.Contrib.DesignExploration.Explore.q_ref
#print axioms Workspace.Deference.Contrib.DesignExploration.Explore.c_ref
#print axioms Workspace.Deference.Contrib.DesignExploration.Explore.c_nonneg
#print axioms Workspace.Deference.Contrib.DesignExploration.Explore.c_le_W
#print axioms Workspace.Deference.Contrib.DesignExploration.Explore.ref_admissible
#print axioms Workspace.Deference.Contrib.DesignExploration.Explore.limsup_of_balance
#print axioms Workspace.Deference.Contrib.DesignExploration.Explore.conclusion1
#print axioms Workspace.Deference.Contrib.DesignExploration.Explore.viol_pt
#print axioms Workspace.Deference.Contrib.DesignExploration.Explore.conclusion2
#print axioms Workspace.Deference.Contrib.DesignExploration.Explore.viol_only_on_proposals
#print axioms Workspace.Deference.Contrib.DesignExploration.Explore.conclusion3
#print axioms Workspace.Deference.Contrib.DesignExploration.Explore.conclusion4_one_sided
#print axioms Workspace.Deference.Contrib.DesignExploration.Explore.conclusion4
#print axioms Workspace.Deference.Contrib.DesignExploration.Explore.conclusion4_on
#print axioms Workspace.Deference.Contrib.DesignExploration.Explore.admissible_of_no_worse
#print axioms Workspace.Deference.Contrib.DesignExploration.Explore.floor
#print axioms Workspace.Deference.Contrib.DesignExploration.Explore.repair_bound
#print axioms Workspace.Deference.Contrib.DesignExploration.Window.conclusion4
#print axioms Workspace.Deference.Contrib.DesignExploration.ofDesign
#print axioms Workspace.Deference.Contrib.DesignExploration.avgHis_scale
#print axioms Workspace.Deference.Contrib.DesignExploration.avgRef_scale
#print axioms Workspace.Deference.Contrib.DesignExploration.ι_ofDesign
#print axioms Workspace.Deference.Contrib.DesignExploration.design_averages
#print axioms Workspace.Deference.Contrib.DesignExploration.design_conclusion4_counts
#print axioms Workspace.Deference.Contrib.DesignExploration.Explore.toExploration
#print axioms Workspace.Deference.Contrib.DesignExploration.Explore.corollary_a_instance
#print axioms Workspace.Deference.Contrib.DesignExploration.Explore.corollary_b_instance
#print axioms Workspace.Deference.Contrib.DesignExploration.Explore.toExploration_reads
#print axioms Workspace.Deference.Contrib.DesignExploration.Drift.Det.refRun
#print axioms Workspace.Deference.Contrib.DesignExploration.Drift.Det.B
#print axioms Workspace.Deference.Contrib.DesignExploration.Drift.Det.Q
#print axioms Workspace.Deference.Contrib.DesignExploration.Drift.Det.B_succ
#print axioms Workspace.Deference.Contrib.DesignExploration.Drift.Det.path
#print axioms Workspace.Deference.Contrib.DesignExploration.Drift.Det.telescoping
#print axioms Workspace.Deference.Contrib.DesignExploration.Drift.Det.drift_le
#print axioms Workspace.Deference.Contrib.DesignExploration.Drift.Det.step_ref
#print axioms Workspace.Deference.Contrib.DesignExploration.Drift.Ker.B
#print axioms Workspace.Deference.Contrib.DesignExploration.Drift.Ker.Q
#print axioms Workspace.Deference.Contrib.DesignExploration.Drift.Ker.val
#print axioms Workspace.Deference.Contrib.DesignExploration.Drift.Ker.gaps
#print axioms Workspace.Deference.Contrib.DesignExploration.Drift.Ker.gapsPos
#print axioms Workspace.Deference.Contrib.DesignExploration.Drift.Ker.drift_eq
#print axioms Workspace.Deference.Contrib.DesignExploration.Drift.Ker.gaps_le
#print axioms Workspace.Deference.Contrib.DesignExploration.Drift.Ker.drift_le
#print axioms Workspace.Deference.Contrib.DesignExploration.Drift.tail
#print axioms Workspace.Deference.Contrib.DesignExploration.Drift.without_common_tail
#print axioms Workspace.Deference.Contrib.DesignExploration.Exec.loss
#print axioms Workspace.Deference.Contrib.DesignExploration.Exec.loss_nonneg
#print axioms Workspace.Deference.Contrib.DesignExploration.Exec.loss_le_one
#print axioms Workspace.Deference.Contrib.DesignExploration.Exec.loss_eq_zero_iff
#print axioms Workspace.Deference.Contrib.DesignExploration.Exec.underRef
#print axioms Workspace.Deference.Contrib.DesignExploration.Exec.underPlan
#print axioms Workspace.Deference.Contrib.DesignExploration.Exec.without_decision
#print axioms Workspace.Deference.Contrib.DesignExploration.Menu.opt
#print axioms Workspace.Deference.Contrib.DesignExploration.Menu.opt_mono
#print axioms Workspace.Deference.Contrib.DesignExploration.Menu.ref_le_opt
#print axioms Workspace.Deference.Contrib.DesignExploration.Menu.opt_le_all
#print axioms Workspace.Deference.Contrib.DesignExploration.W1.value
#print axioms Workspace.Deference.Contrib.DesignExploration.W1.ref_value
#print axioms Workspace.Deference.Contrib.DesignExploration.W1.value_symm
#print axioms Workspace.Deference.Contrib.DesignExploration.W1.w1
#print axioms Workspace.Deference.Contrib.DesignExploration.W1.w1_increasing
#print axioms Workspace.Deference.Contrib.DesignExploration.W2.u
#print axioms Workspace.Deference.Contrib.DesignExploration.W2.e
#print axioms Workspace.Deference.Contrib.DesignExploration.W2.g
#print axioms Workspace.Deference.Contrib.DesignExploration.W2.charge
#print axioms Workspace.Deference.Contrib.DesignExploration.W2.w2
#print axioms Workspace.Deference.Contrib.DesignExploration.W3.charge
#print axioms Workspace.Deference.Contrib.DesignExploration.W3.g
#print axioms Workspace.Deference.Contrib.DesignExploration.W3.charge_eq
#print axioms Workspace.Deference.Contrib.DesignExploration.W3.zero_tolerance
#print axioms Workspace.Deference.Contrib.DesignExploration.W3.recovered
#print axioms Workspace.Deference.Contrib.DesignExploration.W3.unconstrained
#print axioms Workspace.Deference.Contrib.DesignExploration.Good.P
#print axioms Workspace.Deference.Contrib.DesignExploration.Good.sA
#print axioms Workspace.Deference.Contrib.DesignExploration.Good.sR
#print axioms Workspace.Deference.Contrib.DesignExploration.Good.L
#print axioms Workspace.Deference.Contrib.DesignExploration.Good.fa
#print axioms Workspace.Deference.Contrib.DesignExploration.Good.window
#print axioms Workspace.Deference.Contrib.DesignExploration.Good.lag_cases
#print axioms Workspace.Deference.Contrib.DesignExploration.Good.lossA
#print axioms Workspace.Deference.Contrib.DesignExploration.Good.lossA_val
#print axioms Workspace.Deference.Contrib.DesignExploration.Good.lossR
#print axioms Workspace.Deference.Contrib.DesignExploration.Good.cntA_pos
#print axioms Workspace.Deference.Contrib.DesignExploration.Good.cntR_pos
#print axioms Workspace.Deference.Contrib.DesignExploration.Good.sum_coord
#print axioms Workspace.Deference.Contrib.DesignExploration.Good.c_a
#print axioms Workspace.Deference.Contrib.DesignExploration.Good.W_eq
#print axioms Workspace.Deference.Contrib.DesignExploration.Good.b1
#print axioms Workspace.Deference.Contrib.DesignExploration.Good.b2
#print axioms Workspace.Deference.Contrib.DesignExploration.Good.b3
#print axioms Workspace.Deference.Contrib.DesignExploration.Good.balance
#print axioms Workspace.Deference.Contrib.DesignExploration.Good.l1
#print axioms Workspace.Deference.Contrib.DesignExploration.Good.l2
#print axioms Workspace.Deference.Contrib.DesignExploration.Good.l3
#print axioms Workspace.Deference.Contrib.DesignExploration.Good.εbar
#print axioms Workspace.Deference.Contrib.DesignExploration.Good.αbar
#print axioms Workspace.Deference.Contrib.DesignExploration.Good.package
#print axioms Workspace.Deference.Contrib.DesignExploration.Good.conclusions
#print axioms Workspace.Deference.Contrib.DesignExploration.Good.attained
