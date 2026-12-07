/-
# The called-off bet: a conditional price is unbiased on the occasions its condition is realised

Round `prompts/2026-12-05-two-inductor-representation/`, follow-up (`PROMPT-followup.md` §2 B).
The representation is
`projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REPRESENTATION.md`;
this file is step 1 of its §6, the lemma sketched in `READING.md` §9 beside it, in its smallest
form: one condition family, a binary target, settled before the next forecast day.

**Setting** (`Bet`, `Hyp`).  Forecast days `d k`, strictly increasing.  For each episode `k` a
condition `ψ k` and a target `φ k`, sentences of the pinned library, and a floor `η k` in
`(0, 1]`.  Realised indicators `r k` (the condition holds) and `y k` (the target holds): data,
fixed by the deductive process in that every world consistent with stage `d (k + 1)` gives
`ψ k` and `φ k ⋏ ψ k` those values (`Hyp.settled`).  A market `P : History`.

**The forecast** (`fc`, `Bet.forecast`): `min 1 (P(φ ⋏ ψ) / max (P ψ) η)` at day `d k`, the
floored, capped conditional price of the representation, §1.

**The traders** (`Bet.calledOff B up ε`): one per sign `up` and rational `ε`.  Each is a
`LogicalInduction.Trader` built from `B` alone: no market enters its definition.  On day `d k`
it stakes `ε` times its settled wealth on the called-off bet, and on other days does nothing.
The trade coefficients are expressible features of the day's prices; the settled wealth is the
product over earlier episodes of `1 + ε · (realised gain)`, an expressible feature of earlier
prices whose rational constants are the realised indicators.  With `up = true` it buys
`φ k ⋏ ψ k` and sells `forecast` shares of `ψ k`, scaled by a gate (`gt`) that is `1` where
the ratio is uncapped and falls to `0` as the joint price rises above the floored condition
price; with `up = false` it takes the other side, ungated.

**The payoff identity** (`gain_up_eq`, `gain_down_eq`, `payoff_identity`, `Bet.value_at`): in a
world with payouts `w₂` on `ψ k` and `w₂ · w_φ` on `φ k ⋏ ψ k`, the unit trade is worth
`± w₂ (w_φ − c) ∓ (a − c b)`, and where the floor and the cap do not bind the cost `a − c b`
is zero.  `gain_ge`: in every case the unit gain is at least `± w₂ (w_φ − c) − 2 η`, so what
the trade costs off the realised occasions is at most twice the floor.

**The theorem** (`Bet.bias_le`, `Bet.bias_le_eps`, `Bet.unbiased`).  Under `Hyp` (the floor has
bounded partial sums; the two prices at forecast days are nonnegative; settlement; a
consistent world at every stage; the realised count diverges): if `calledOff B up ε` does not
exploit `P` relative to `DP`, the average of `± (1_{φ k} − forecast k)` over the realised
occasions before `n` has `limsup ≤ 4 ε` (`bias_le_eps`, `ε ≤ 1/6`); if none of them does for
rational `ε` in `(0, 1/6]`, `limsup ≤ 0` (`bias_le`); both signs give the two-sided statement
(`unbiased`).  The normaliser is the realised count: no hypothesis mentions the density of the
realised occasions among the episodes.

The hypothesis is on a family of traders in `ε` for each sign, as the representation's test
traders are, and not on two traders; `bias_le_eps` is what two traders give.

**A witness** (`Witness`): conditions realised exactly at the powers of two, so that the
realised count before `n` is at most `Nat.log 2 n + 1` (`Witness.count_le_log`) and is at
least `j` before `2 ^ j` (`Witness.le_count`); the market that prices every sentence at its
truth value in the realised world; `Witness.hyp` and `Witness.not_exploits` inhabit the
hypotheses, and `Witness.unbiased` is the conclusion on it.

**For a logical inductor** (`Bet.unbiased_of_inductor`): the price hypothesis holds, and the
no-exploitation hypothesis follows once the traders are efficiently computable, which is
assumed there and not proved; that statement has no witness.

Not here: a menu of exclusive conditions bet on together; positions open for more than one
episode; a `[0,1]`-valued target; that the traders are efficiently computable when the
indicators are.

Names are provisional (`AGENTS.md` standard 6).
-/
import LogicalInduction.Framework.Criterion
import Workspace.Deference.Contrib.DesignExploration
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Workspace.Deference.Contrib.CalledOffBet

open LogicalInduction
open Workspace.Deference.Contrib.DeconfusingCorrigibility (LimsupLE)
open Workspace.Deference.Contrib.DesignTheorem (M avg)
open Workspace.Deference.Contrib.DesignExploration

/-! ## The forecast, the gate and the unit gain, as functions of two prices -/

/-- The floored, capped conditional price: `min 1 (a / max b η)` for joint price `a`, condition
price `b` and floor `η`. -/
noncomputable def fc (a b η : ℝ) : ℝ := min 1 (a / max b η)

/-- The gate of the buying side: `1` where `a ≤ max b η`, falling linearly to `0` at
`a = max b η + η`. -/
noncomputable def gt (a b η : ℝ) : ℝ := max 0 (1 - max 0 (a - max b η) / η)

/-- The sign of a side. -/
noncomputable def sg (up : Bool) : ℝ := if up = true then 1 else -1

/-- The gain of one unit of the called-off trade at prices `a`, `b` when the joint sentence
pays `w₁` and the condition pays `w₂`. -/
noncomputable def gain (up : Bool) (a b η w₁ w₂ : ℝ) : ℝ :=
  if up = true then gt a b η * ((w₁ - a) - fc a b η * (w₂ - b))
  else -((w₁ - a) - fc a b η * (w₂ - b))

theorem fc_nonneg {a b η : ℝ} (ha : 0 ≤ a) (hη : 0 < η) : 0 ≤ fc a b η :=
  le_min zero_le_one (div_nonneg ha (lt_of_lt_of_le hη (le_max_right _ _)).le)

theorem fc_le_one (a b η : ℝ) : fc a b η ≤ 1 := min_le_left _ _

theorem gt_nonneg (a b η : ℝ) : 0 ≤ gt a b η := le_max_left _ _

theorem gt_le_one (a b : ℝ) {η : ℝ} (hη : 0 < η) : gt a b η ≤ 1 := by
  have h : 0 ≤ max 0 (a - max b η) / η := div_nonneg (le_max_left _ _) hη.le
  exact max_le zero_le_one (by linarith)

theorem fc_of_le {a b η : ℝ} (hη : 0 < η) (h : a ≤ max b η) : fc a b η = a / max b η :=
  min_eq_right ((div_le_one (lt_of_lt_of_le hη (le_max_right _ _))).2 h)

theorem fc_of_ge {a b η : ℝ} (hη : 0 < η) (h : max b η ≤ a) : fc a b η = 1 :=
  min_eq_left ((one_le_div (lt_of_lt_of_le hη (le_max_right _ _))).2 h)

theorem gt_of_le {a b η : ℝ} (h : a ≤ max b η) : gt a b η = 1 := by
  unfold gt
  rw [max_eq_left (sub_nonpos.2 h)]
  simp

theorem sg_mul_self (up : Bool) : sg up * sg up = 1 := by
  cases up <;> simp [sg]

/-- The cost `a − c b` of the uncapped trade lies in `[0, η]`. -/
theorem cost_bounds {a b η m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hη : 0 < η)
    (hm : m = b ∨ m = η) (hbm : b ≤ m) (hηm : η ≤ m) (h : a ≤ m) :
    0 ≤ a - a / m * b ∧ a - a / m * b ≤ η := by
  have hmpos : 0 < m := lt_of_lt_of_le hη hηm
  have e : a - a / m * b = a * (m - b) / m := by field_simp
  rw [e]
  constructor
  · exact div_nonneg (mul_nonneg ha (sub_nonneg.2 hbm)) hmpos.le
  · rw [div_le_iff₀ hmpos]
    rcases hm with h1 | h1
    · rw [h1]
      nlinarith [mul_nonneg hη.le hb]
    · rw [h1] at h ⊢
      nlinarith [mul_nonneg ha hb, mul_le_mul_of_nonneg_right h hη.le]

/-- Where the ratio is capped, the gated buying side pays at most twice the floor. -/
theorem gate_cost {a b η : ℝ} (hb : 0 ≤ b) (hη : 0 < η) (h : max b η ≤ a) :
    gt a b η * (a - b) ≤ 2 * η := by
  have hmb : max b η - b ≤ η := by
    rcases max_choice b η with h1 | h1 <;> rw [h1] <;> linarith
  by_cases ht : η ≤ a - max b η
  · have h0 : gt a b η = 0 := by
      unfold gt
      rw [max_eq_right (sub_nonneg.2 h)]
      apply max_eq_left
      have := (one_le_div hη).2 ht
      linarith
    rw [h0, zero_mul]
    linarith
  · push Not at ht
    have hab : 0 ≤ a - b := by linarith [le_max_left b η]
    calc gt a b η * (a - b) ≤ 1 * (a - b) := mul_le_mul_of_nonneg_right (gt_le_one a b hη) hab
      _ ≤ 2 * η := by linarith

/-- **The payoff identity, selling side**: the unit gain is the called-off payoff with the sign
reversed, plus the cost `a − c b`. -/
theorem gain_down_eq (a b η w₂ wφ : ℝ) :
    gain false a b η (w₂ * wφ) w₂ = -(w₂ * (wφ - fc a b η)) + (a - fc a b η * b) := by
  simp only [gain, Bool.false_eq_true, if_false]
  ring

/-- **The payoff identity, buying side**: the unit gain is the gate times the called-off payoff
less the cost `a − c b`. -/
theorem gain_up_eq (a b η w₂ wφ : ℝ) :
    gain true a b η (w₂ * wφ) w₂ =
      gt a b η * (w₂ * (wφ - fc a b η) - (a - fc a b η * b)) := by
  simp only [gain, if_true]
  ring

/-- **The payoff identity where neither the floor nor the cap binds** (`η ≤ b`, `a ≤ b`): the
trade costs nothing, and is worth `± w₂ (w_φ − a / b)`: nothing where the condition fails, the
forecast error where it holds. -/
theorem payoff_identity (up : Bool) {a b η : ℝ} (hη : 0 < η) (hb : η ≤ b) (hab : a ≤ b)
    (w₂ wφ : ℝ) :
    gain up a b η (w₂ * wφ) w₂ = sg up * (w₂ * (wφ - a / b)) := by
  have hm : max b η = b := max_eq_left hb
  have hbpos : 0 < b := lt_of_lt_of_le hη hb
  have hc : fc a b η = a / b := by rw [fc_of_le hη (by rw [hm]; exact hab), hm]
  have hg : gt a b η = 1 := gt_of_le (by rw [hm]; exact hab)
  have hcost : a - a / b * b = 0 := by rw [div_mul_cancel₀ a hbpos.ne']; ring
  cases up
  · rw [gain_down_eq, hc, hcost]
    simp [sg]
  · rw [gain_up_eq, hc, hg, hcost]
    simp [sg]

/-- **The unit gain is at least the called-off payoff less twice the floor**, at any
nonnegative prices and in any world. -/
theorem gain_ge (up : Bool) {a b η w₂ wφ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hη : 0 < η)
    (h2 : 0 ≤ w₂) (hφ' : wφ ≤ 1) :
    sg up * (w₂ * (wφ - fc a b η)) - 2 * η ≤ gain up a b η (w₂ * wφ) w₂ := by
  have hbm : b ≤ max b η := le_max_left _ _
  have hηm : η ≤ max b η := le_max_right _ _
  rcases le_total a (max b η) with h | h
  · have hc : fc a b η = a / max b η := fc_of_le hη h
    have hg : gt a b η = 1 := gt_of_le h
    obtain ⟨hκ0, hκ1⟩ := cost_bounds ha hb hη (max_choice b η) hbm hηm h
    cases up
    · rw [gain_down_eq, hc]
      simp only [sg, Bool.false_eq_true, if_false]
      linarith
    · rw [gain_up_eq, hc, hg]
      simp only [sg, if_true]
      linarith
  · have hc : fc a b η = 1 := fc_of_ge hη h
    cases up
    · rw [gain_down_eq, hc]
      simp only [sg, Bool.false_eq_true, if_false]
      linarith
    · rw [gain_up_eq, hc]
      simp only [sg, if_true]
      have hX : w₂ * (wφ - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h2 (by linarith)
      have hg0 := gt_nonneg a b η
      have hg1 := gt_le_one a b hη
      have h1 : w₂ * (wφ - 1) ≤ gt a b η * (w₂ * (wφ - 1)) := by
        nlinarith [mul_nonneg (sub_nonneg.2 hg1) (neg_nonneg.2 hX)]
      have h3 := gate_cost hb hη h
      have e : gt a b η * (w₂ * (wφ - 1) - (a - 1 * b)) =
          gt a b η * (w₂ * (wφ - 1)) - gt a b η * (a - b) := by ring
      rw [e]
      linarith

theorem gain_self (up : Bool) (a b η : ℝ) : gain up a b η a b = 0 := by
  unfold gain
  split_ifs <;> simp

/-- A crude upper bound on the unit gain at prices and payouts in `[0, 1]`. -/
theorem gain_le_two (up : Bool) {a b η w₁ w₂ : ℝ} (hη : 0 < η) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (h1 : 0 ≤ w₁) (h1' : w₁ ≤ 1) (h2 : 0 ≤ w₂) (h2' : w₂ ≤ 1) :
    gain up a b η w₁ w₂ ≤ 2 := by
  have hc0 := fc_nonneg (b := b) ha hη
  have hc1 := fc_le_one a b η
  have hin1 : (w₁ - a) - fc a b η * (w₂ - b) ≤ 2 := by
    nlinarith [mul_nonneg hc0 hb, mul_nonneg hc0 h2, mul_nonneg (sub_nonneg.2 hc1) hb]
  have hin2 : -2 ≤ (w₁ - a) - fc a b η * (w₂ - b) := by
    nlinarith [mul_nonneg hc0 hb, mul_nonneg hc0 h2, mul_nonneg (sub_nonneg.2 hc1) h2,
      mul_nonneg hc0 (sub_nonneg.2 h2')]
  cases up
  · simp only [gain, Bool.false_eq_true, if_false]
    linarith
  · simp only [gain, if_true]
    have hg0 := gt_nonneg a b η
    have hg1 := gt_le_one a b hη
    nlinarith [mul_nonneg hg0 (sub_nonneg.2 hin1), mul_nonneg (sub_nonneg.2 hg1) (by linarith : (0:ℝ) ≤ 2)]

/-- `exp (t − 2 t²) ≤ 1 + t` for `t ≥ −1/2`. -/
theorem exp_lower {t : ℝ} (ht : -(1 / 2) ≤ t) : Real.exp (t - 2 * t ^ 2) ≤ 1 + t := by
  have h1 : 1 - (t - 2 * t ^ 2) ≤ Real.exp (-(t - 2 * t ^ 2)) := by
    have := Real.add_one_le_exp (-(t - 2 * t ^ 2))
    linarith
  have hpos : 0 < 1 - (t - 2 * t ^ 2) := by nlinarith [sq_nonneg (t - 1 / 4)]
  have hE : 0 < Real.exp (t - 2 * t ^ 2) := Real.exp_pos _
  have hprod : Real.exp (t - 2 * t ^ 2) * Real.exp (-(t - 2 * t ^ 2)) = 1 := by
    rw [← Real.exp_add]
    simp
  have h2 : Real.exp (t - 2 * t ^ 2) * (1 - (t - 2 * t ^ 2)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h1 hE.le).trans hprod.le
  have h3 : 1 ≤ (1 + t) * (1 - (t - 2 * t ^ 2)) := by
    nlinarith [mul_nonneg (sq_nonneg t) (by linarith : (0:ℝ) ≤ 1 + 2 * t)]
  exact le_of_mul_le_mul_right (h2.trans h3) hpos

/-! ## Expressible features -/

/-- Negation of a feature. -/
def eNeg (e : EF) : EF := EF.mul (EF.const (-1)) e

/-- Difference of two features. -/
def eSub (e f : EF) : EF := EF.add e (eNeg f)

/-- Minimum of two features. -/
def eMin (e f : EF) : EF := eNeg (EF.max (eNeg e) (eNeg f))

theorem d_price (χ : Sentence) (n : ℕ) (V : History) : (EF.price χ n).denote V = V n χ := rfl
theorem d_const (q : ℚ) (V : History) : (EF.const q).denote V = (q : ℝ) := rfl
theorem d_add (e f : EF) (V : History) : (EF.add e f).denote V = e.denote V + f.denote V := rfl
theorem d_mul (e f : EF) (V : History) : (EF.mul e f).denote V = e.denote V * f.denote V := rfl
theorem d_max (e f : EF) (V : History) :
    (EF.max e f).denote V = max (e.denote V) (f.denote V) := rfl
theorem d_recip (e : EF) (V : History) :
    (EF.safeRecip e).denote V = (max 1 (e.denote V))⁻¹ := rfl

theorem d_neg (e : EF) (V : History) : (eNeg e).denote V = -(e.denote V) := by
  simp [eNeg, d_mul, d_const]

theorem d_sub (e f : EF) (V : History) : (eSub e f).denote V = e.denote V - f.denote V := by
  simp [eSub, d_add, d_neg, sub_eq_add_neg]

theorem d_min (e f : EF) (V : History) :
    (eMin e f).denote V = min (e.denote V) (f.denote V) := by
  simp [eMin, d_neg, max_neg_neg]

theorem rk_price (χ : Sentence) {m n : ℕ} (h : m ≤ n) : (EF.price χ m).rank ≤ n := h
theorem rk_const (q : ℚ) (n : ℕ) : (EF.const q).rank ≤ n := Nat.zero_le n
theorem rk_add {e f : EF} {n : ℕ} (he : e.rank ≤ n) (hf : f.rank ≤ n) : (EF.add e f).rank ≤ n :=
  Nat.max_le.mpr ⟨he, hf⟩
theorem rk_mul {e f : EF} {n : ℕ} (he : e.rank ≤ n) (hf : f.rank ≤ n) : (EF.mul e f).rank ≤ n :=
  Nat.max_le.mpr ⟨he, hf⟩
theorem rk_max {e f : EF} {n : ℕ} (he : e.rank ≤ n) (hf : f.rank ≤ n) : (EF.max e f).rank ≤ n :=
  Nat.max_le.mpr ⟨he, hf⟩
theorem rk_recip {e : EF} {n : ℕ} (he : e.rank ≤ n) : (EF.safeRecip e).rank ≤ n := he
theorem rk_neg {e : EF} {n : ℕ} (he : e.rank ≤ n) : (eNeg e).rank ≤ n := rk_mul (rk_const _ _) he
theorem rk_sub {e f : EF} {n : ℕ} (he : e.rank ≤ n) (hf : f.rank ≤ n) : (eSub e f).rank ≤ n :=
  rk_add he (rk_neg hf)
theorem rk_min {e f : EF} {n : ℕ} (he : e.rank ≤ n) (hf : f.rank ≤ n) : (eMin e f).rank ≤ n :=
  rk_neg (rk_max (rk_neg he) (rk_neg hf))

theorem recip_floor {b h : ℝ} (hh : 0 < h) : h⁻¹ * (max 1 (h⁻¹ * b))⁻¹ = (max b h)⁻¹ := by
  have e : max 1 (h⁻¹ * b) = h⁻¹ * max b h := by
    rw [mul_max_of_nonneg _ _ (inv_nonneg.2 hh.le), inv_mul_cancel₀ hh.ne', max_comm]
  have hm : 0 < max b h := lt_of_lt_of_le hh (le_max_right _ _)
  rw [e]
  field_simp

theorem cast_le_sixth {ε : ℚ} (h : ε ≤ 1 / 6) : (ε : ℝ) ≤ 1 / 6 := by
  have h6 : 6 * ε ≤ 1 := by linarith
  have h6' : (6 : ℝ) * (ε : ℝ) ≤ 1 := by exact_mod_cast h6
  linarith

/-- A Boolean as a rational constant. -/
def qi (b : Bool) : ℚ := if b = true then 1 else 0

theorem qi_cast (s : ℕ → Bool) (k : ℕ) : ((qi (s k) : ℚ) : ℝ) = ι s k := by
  unfold qi ι
  split_ifs <;> simp

/-! ## The bet and its traders -/

/-- The data of a family of called-off bets: forecast days, conditions, targets, floors, and
the realised indicators. -/
structure Bet where
  /-- The forecast day of episode `k`. -/
  d : ℕ → ℕ
  /-- The target of episode `k`. -/
  φ : ℕ → Sentence
  /-- The condition of episode `k`. -/
  ψ : ℕ → Sentence
  /-- The floor on the condition's price at episode `k`. -/
  η : ℕ → ℚ
  /-- Whether the condition of episode `k` is realised. -/
  r : ℕ → Bool
  /-- Whether the target of episode `k` holds; read only where `r k`. -/
  y : ℕ → Bool
  d_strictMono : StrictMono d
  η_pos : ∀ k, 0 < η k
  η_le_one : ∀ k, η k ≤ 1

namespace Bet

variable (B : Bet)

theorem le_d (k : ℕ) : k ≤ B.d k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (B.d_strictMono (Nat.lt_succ_self k)))

theorem ηr_pos (k : ℕ) : (0 : ℝ) < (B.η k : ℝ) := by exact_mod_cast B.η_pos k

theorem ηr_le_one (k : ℕ) : (B.η k : ℝ) ≤ 1 := by exact_mod_cast B.η_le_one k

/-- The joint price feature at episode `k`. -/
def eA (k : ℕ) : EF := EF.price (B.φ k ⋏ B.ψ k) (B.d k)

/-- The condition's price feature at episode `k`. -/
def eB (k : ℕ) : EF := EF.price (B.ψ k) (B.d k)

/-- The forecast as a feature of the day's prices. -/
def eFc (k : ℕ) : EF :=
  eMin (EF.const 1) (EF.mul (B.eA k)
    (EF.mul (EF.const (B.η k)⁻¹) (EF.safeRecip (EF.mul (EF.const (B.η k)⁻¹) (B.eB k)))))

/-- The gate as a feature of the day's prices. -/
def eGt (k : ℕ) : EF :=
  EF.max (EF.const 0) (eSub (EF.const 1)
    (EF.mul (EF.const (B.η k)⁻¹)
      (EF.max (EF.const 0) (eSub (B.eA k) (EF.max (B.eB k) (EF.const (B.η k)))))))

/-- The realised unit gain of episode `k` as a feature: the payouts are the realised
indicators, entered as constants. -/
def eGain (up : Bool) (k : ℕ) : EF :=
  if up = true then
    EF.mul (B.eGt k)
      (eSub (eSub (EF.const (qi (B.r k) * qi (B.y k))) (B.eA k))
        (EF.mul (B.eFc k) (eSub (EF.const (qi (B.r k))) (B.eB k))))
  else
    eNeg (eSub (eSub (EF.const (qi (B.r k) * qi (B.y k))) (B.eA k))
        (EF.mul (B.eFc k) (eSub (EF.const (qi (B.r k))) (B.eB k))))

/-- Settled wealth before episode `k`, as a feature of earlier prices. -/
def eWealth (up : Bool) (ε : ℚ) : ℕ → EF
  | 0 => EF.const 1
  | k + 1 => EF.mul (eWealth up ε k) (EF.add (EF.const 1) (EF.mul (EF.const ε) (B.eGain up k)))

/-- The trades of episode `k`. -/
def trades (up : Bool) (ε : ℚ) (k : ℕ) : List (EF × Sentence) :=
  if up = true then
    [(EF.mul (EF.mul (EF.const ε) (B.eWealth up ε k)) (B.eGt k), B.φ k ⋏ B.ψ k),
     (eNeg (EF.mul (EF.mul (EF.mul (EF.const ε) (B.eWealth up ε k)) (B.eGt k)) (B.eFc k)),
       B.ψ k)]
  else
    [(eNeg (EF.mul (EF.const ε) (B.eWealth up ε k)), B.φ k ⋏ B.ψ k),
     (EF.mul (EF.mul (EF.const ε) (B.eWealth up ε k)) (B.eFc k), B.ψ k)]

theorem rank_eFc {k n : ℕ} (h : B.d k ≤ n) : (B.eFc k).rank ≤ n :=
  rk_min (rk_const _ _) (rk_mul (rk_price _ h)
    (rk_mul (rk_const _ _) (rk_recip (rk_mul (rk_const _ _) (rk_price _ h)))))

theorem rank_eGt {k n : ℕ} (h : B.d k ≤ n) : (B.eGt k).rank ≤ n :=
  rk_max (rk_const _ _) (rk_sub (rk_const _ _) (rk_mul (rk_const _ _)
    (rk_max (rk_const _ _) (rk_sub (rk_price _ h) (rk_max (rk_price _ h) (rk_const _ _))))))

theorem rank_eGain (up : Bool) {k n : ℕ} (h : B.d k ≤ n) : (B.eGain up k).rank ≤ n := by
  have hcore : (eSub (eSub (EF.const (qi (B.r k) * qi (B.y k))) (B.eA k))
      (EF.mul (B.eFc k) (eSub (EF.const (qi (B.r k))) (B.eB k)))).rank ≤ n :=
    rk_sub (rk_sub (rk_const _ _) (rk_price _ h))
      (rk_mul (B.rank_eFc h) (rk_sub (rk_const _ _) (rk_price _ h)))
  cases up
  · simp only [eGain, Bool.false_eq_true, if_false]
    exact rk_neg hcore
  · simp only [eGain, if_true]
    exact rk_mul (B.rank_eGt h) hcore

theorem rank_eWealth (up : Bool) (ε : ℚ) (k : ℕ) : (B.eWealth up ε k).rank ≤ B.d k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      have hk : B.d k ≤ B.d (k + 1) := (B.d_strictMono (Nat.lt_succ_self k)).le
      exact rk_mul (ih.trans hk)
        (rk_add (rk_const _ _) (rk_mul (rk_const _ _) (B.rank_eGain up hk)))

theorem rank_trades (up : Bool) (ε : ℚ) (k : ℕ) :
    ∀ p ∈ B.trades up ε k, p.1.rank ≤ B.d k := by
  have hW := B.rank_eWealth up ε k
  have hS : (EF.mul (EF.const ε) (B.eWealth up ε k)).rank ≤ B.d k := rk_mul (rk_const _ _) hW
  have hG := B.rank_eGt (le_refl (B.d k))
  have hF := B.rank_eFc (le_refl (B.d k))
  intro p hp
  cases up
  · simp only [trades, Bool.false_eq_true, if_false, List.mem_cons, List.mem_nil_iff,
      or_false] at hp
    rcases hp with rfl | rfl
    · exact rk_neg hS
    · exact rk_mul hS hF
  · simp only [trades, if_true, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact rk_mul hS hG
    · exact rk_neg (rk_mul (rk_mul hS hG) hF)

open Classical in
/-- **The called-off trader** of side `up` and stake fraction `ε`: on forecast day `d k` the
trades of episode `k`, on other days nothing.  Defined from the bet alone. -/
noncomputable def calledOff (up : Bool) (ε : ℚ) : Trader where
  strat n :=
    if h : ∃ k, B.d k = n then
      ⟨B.trades up ε h.choose,
        fun p hp => (B.rank_trades up ε h.choose p hp).trans (le_of_eq h.choose_spec)⟩
    else ⟨[], by simp⟩

theorem strat_at (up : Bool) (ε : ℚ) (k : ℕ) :
    ((B.calledOff up ε).strat (B.d k)).trades = B.trades up ε k := by
  have h : ∃ j, B.d j = B.d k := ⟨k, rfl⟩
  have hk : h.choose = k := B.d_strictMono.injective h.choose_spec
  simp only [calledOff, dif_pos h]
  rw [hk]

theorem strat_off (up : Bool) (ε : ℚ) {n : ℕ} (h : ¬ ∃ k, B.d k = n) :
    ((B.calledOff up ε).strat n).trades = [] := by
  simp only [calledOff, dif_neg h]

/-! ## Against a market -/

variable (P : History)

/-- The joint price at the forecast day. -/
noncomputable def a (k : ℕ) : ℝ := P (B.d k) (B.φ k ⋏ B.ψ k)

/-- The condition's price at the forecast day. -/
noncomputable def b (k : ℕ) : ℝ := P (B.d k) (B.ψ k)

/-- **The forecast** of episode `k`: the floored, capped conditional price on day `d k`. -/
noncomputable def forecast (k : ℕ) : ℝ := fc (B.a P k) (B.b P k) (B.η k)

/-- The realised unit gain of episode `k`. -/
noncomputable def rgain (up : Bool) (k : ℕ) : ℝ :=
  gain up (B.a P k) (B.b P k) (B.η k) (ι B.r k * ι B.y k) (ι B.r k)

/-- Settled wealth before episode `k`. -/
noncomputable def wealth (up : Bool) (ε : ℚ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => wealth up ε k * (1 + (ε : ℝ) * B.rgain P up k)

theorem den_eFc (k : ℕ) : (B.eFc k).denote P = B.forecast P k := by
  simp only [eFc, eA, eB, d_min, d_mul, d_const, d_recip, d_price, forecast, fc, a, b]
  rw [Rat.cast_one, Rat.cast_inv, recip_floor (B.ηr_pos k), div_eq_mul_inv]

theorem den_eGt (k : ℕ) : (B.eGt k).denote P = gt (B.a P k) (B.b P k) (B.η k) := by
  simp only [eGt, eA, eB, d_max, d_sub, d_mul, d_const, d_price, gt, a, b]
  rw [Rat.cast_zero, Rat.cast_one, Rat.cast_inv, div_eq_inv_mul]

theorem den_eGain (up : Bool) (k : ℕ) : (B.eGain up k).denote P = B.rgain P up k := by
  cases up
  · simp only [eGain, Bool.false_eq_true, if_false, d_neg, d_sub, d_mul, d_const, den_eFc,
      rgain, gain, Rat.cast_mul, qi_cast]
    rfl
  · simp only [eGain, if_true, d_sub, d_mul, d_const, den_eFc, den_eGt, rgain, gain,
      Rat.cast_mul, qi_cast]
    rfl

theorem den_eWealth (up : Bool) (ε : ℚ) (k : ℕ) :
    (B.eWealth up ε k).denote P = B.wealth P up ε k := by
  induction k with
  | zero => simp [eWealth, wealth, d_const]
  | succ k ih =>
      simp only [eWealth, wealth, d_mul, d_add, d_const, den_eGain, ih, Rat.cast_one]

/-- **The value of the day's strategy**: stake times the unit gain at the world's payouts. -/
theorem value_at (up : Bool) (ε : ℚ) (w : Sentence → ℝ) (k : ℕ) :
    ((B.calledOff up ε).strat (B.d k)).value P w =
      (ε : ℝ) * B.wealth P up ε k *
        gain up (B.a P k) (B.b P k) (B.η k) (w (B.φ k ⋏ B.ψ k)) (w (B.ψ k)) := by
  unfold Strategy.value
  rw [B.strat_at up ε k]
  cases up
  · simp only [trades, Bool.false_eq_true, if_false, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, d_neg, d_mul, d_const, den_eFc, den_eWealth, gain, forecast, a, b]
    ring
  · simp only [trades, if_true, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, d_neg, d_mul, d_const, den_eFc, den_eGt, den_eWealth, gain, forecast, a, b]
    ring

theorem value_off (up : Bool) (ε : ℚ) (w : Sentence → ℝ) {n : ℕ} (h : ¬ ∃ k, B.d k = n) :
    ((B.calledOff up ε).strat n).value P w = 0 := by
  unfold Strategy.value
  rw [B.strat_off up ε h]
  simp

/-- The number of episodes whose forecast day is at most `n`. -/
noncomputable def epi (n : ℕ) : ℕ := sInf {k | n < B.d k}

theorem epi_spec (n : ℕ) : n < B.d (B.epi n) :=
  Nat.sInf_mem (s := {k | n < B.d k}) ⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self n) (B.le_d _)⟩

theorem lt_epi_iff (n k : ℕ) : k < B.epi n ↔ B.d k ≤ n := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have : B.epi n ≤ k := Nat.sInf_le (s := {k | n < B.d k}) hc
    omega
  · intro h
    by_contra hc
    push Not at hc
    have h1 := B.d_strictMono.monotone hc
    have h2 := B.epi_spec n
    omega

theorem epi_at (m : ℕ) : B.epi (B.d m) = m + 1 :=
  le_antisymm
    (Nat.sInf_le (s := {k | B.d m < B.d k}) (B.d_strictMono (Nat.lt_succ_self m)))
    (Nat.succ_le_of_lt ((B.lt_epi_iff (B.d m) m).2 le_rfl))

/-- **Net worth** on day `n` in world `v`: the sum over the episodes forecast by day `n` of
stake times unit gain. -/
theorem netWorth_eq (up : Bool) (ε : ℚ) (v : PCWorld) (n : ℕ) :
    (B.calledOff up ε).netWorth P v n =
      ∑ k ∈ Finset.range (B.epi n), (ε : ℝ) * B.wealth P up ε k *
        gain up (B.a P k) (B.b P k) (B.η k) (v.payout (B.φ k ⋏ B.ψ k)) (v.payout (B.ψ k)) := by
  unfold Trader.netWorth
  have hset : (Finset.range (n + 1)).filter (fun k => B.d k ≤ n) = Finset.range (B.epi n) := by
    ext k
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range, B.lt_epi_iff]
    exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_le ((B.le_d k).trans h), h⟩⟩
  rw [← hset]
  have hsub : ((Finset.range (n + 1)).filter (fun k => B.d k ≤ n)).image B.d ⊆
      Finset.range (n + 1) := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hi
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hk).2)
  have hzero : ∀ i ∈ Finset.range (n + 1),
      i ∉ ((Finset.range (n + 1)).filter (fun k => B.d k ≤ n)).image B.d →
      ((B.calledOff up ε).strat i).value P v.payout = 0 := by
    intro i hi hni
    apply B.value_off P up ε
    rintro ⟨k, rfl⟩
    have hk : B.d k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
    exact hni (Finset.mem_image.2 ⟨k, Finset.mem_filter.2
      ⟨Finset.mem_range.2 (Nat.lt_succ_of_le ((B.le_d k).trans hk)), hk⟩, rfl⟩)
  rw [← Finset.sum_subset hsub hzero,
    Finset.sum_image (fun x _ y _ h => B.d_strictMono.injective h)]
  exact Finset.sum_congr rfl fun k _ => B.value_at P up ε v.payout k

theorem wealth_sum (up : Bool) (ε : ℚ) (m : ℕ) :
    ∑ k ∈ Finset.range m, (ε : ℝ) * B.wealth P up ε k * B.rgain P up k =
      B.wealth P up ε m - 1 := by
  induction m with
  | zero => simp [wealth]
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [wealth]
      ring

theorem payout_and (v : PCWorld) (χ ξ : Sentence) :
    v.payout (χ ⋏ ξ) = v.payout ξ * v.payout χ := by
  by_cases h1 : v.Holds χ <;> by_cases h2 : v.Holds ξ <;>
    simp [PCWorld.payout, PCWorld.holds_and, h1, h2]

/-! ## The hypotheses -/

/-- **The hypotheses on the market and the deductive process.** -/
structure Hyp (DP : DeductiveProcess) : Prop where
  /-- The floor has bounded partial sums (it is summable, being positive). -/
  floor_summable : ∃ H : ℝ, ∀ n, ∑ k ∈ Finset.range n, (B.η k : ℝ) ≤ H
  /-- The two prices used at a forecast day are nonnegative. -/
  price_nonneg : ∀ k, 0 ≤ B.a P k ∧ 0 ≤ B.b P k
  /-- **Settlement before the next forecast day**: every world consistent with stage
  `d (k + 1)` gives the condition and the joint sentence of episode `k` their realised
  values. -/
  settled : ∀ k (v : PCWorld), v.ConsistentWith (DP.D (B.d (k + 1))) →
    (v.Holds (B.ψ k) ↔ B.r k = true) ∧
      (v.Holds (B.φ k ⋏ B.ψ k) ↔ (B.y k = true ∧ B.r k = true))
  /-- Every stage of the deductive process has a consistent world. -/
  consistent : ∀ n, ∃ v : PCWorld, v.ConsistentWith (DP.D n)
  /-- The realised count tends to infinity. -/
  diverges : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt B.r n

variable {B P} {DP : DeductiveProcess}

theorem Hyp.payout_cond (h : B.Hyp P DP) {k : ℕ} {v : PCWorld}
    (hv : v.ConsistentWith (DP.D (B.d (k + 1)))) : v.payout (B.ψ k) = ι B.r k := by
  have h1 := (h.settled k v hv).1
  by_cases hr : B.r k = true
  · have : v.Holds (B.ψ k) := h1.2 hr
    simp [PCWorld.payout, this, ι, hr]
  · have : ¬ v.Holds (B.ψ k) := fun hh => hr (h1.1 hh)
    simp [PCWorld.payout, this, ι, hr]

theorem Hyp.payout_joint (h : B.Hyp P DP) {k : ℕ} {v : PCWorld}
    (hv : v.ConsistentWith (DP.D (B.d (k + 1)))) :
    v.payout (B.φ k ⋏ B.ψ k) = ι B.r k * ι B.y k := by
  have h1 := (h.settled k v hv).2
  by_cases hj : B.y k = true ∧ B.r k = true
  · have : v.Holds (B.φ k ⋏ B.ψ k) := h1.2 hj
    simp [PCWorld.payout, this, ι, hj.1, hj.2]
  · have hn : ¬ v.Holds (B.φ k ⋏ B.ψ k) := fun hh => hj (h1.1 hh)
    have : ι B.r k * ι B.y k = 0 := by
      by_cases hr : B.r k = true
      · by_cases hy : B.y k = true
        · exact absurd ⟨hy, hr⟩ hj
        · simp [ι, hy]
      · simp [ι, hr]
    simp [PCWorld.payout, hn, this]

theorem ι_le_one (s : ℕ → Bool) (k : ℕ) : ι s k ≤ 1 := by
  unfold ι
  split_ifs <;> norm_num

theorem ι_sq (s : ℕ → Bool) (k : ℕ) : ι s k * ι s k = ι s k := by
  unfold ι
  split_ifs <;> norm_num

/-- The signed forecast error on a realised occasion, zero elsewhere. -/
noncomputable def z (B : Bet) (P : History) (up : Bool) (k : ℕ) : ℝ :=
  sg up * (ι B.r k * (ι B.y k - B.forecast P k))

theorem Hyp.forecast_nonneg (h : B.Hyp P DP) (k : ℕ) : 0 ≤ B.forecast P k :=
  fc_nonneg (h.price_nonneg k).1 (B.ηr_pos k)

theorem forecast_le_one (B : Bet) (P : History) (k : ℕ) : B.forecast P k ≤ 1 := fc_le_one _ _ _

theorem Hyp.rgain_ge (h : B.Hyp P DP) (up : Bool) (k : ℕ) :
    z B P up k - 2 * (B.η k : ℝ) ≤ B.rgain P up k :=
  gain_ge up (h.price_nonneg k).1 (h.price_nonneg k).2 (B.ηr_pos k) (ι_nonneg _ _)
    (ι_le_one _ _)

theorem Hyp.z_sq_le (h : B.Hyp P DP) (up : Bool) (k : ℕ) : z B P up k ^ 2 ≤ ι B.r k := by
  have h0 := h.forecast_nonneg k
  have h1 := forecast_le_one B P k
  have hy0 := ι_nonneg B.y k
  have hy1 := ι_le_one B.y k
  have hr0 := ι_nonneg B.r k
  have hx : (ι B.y k - B.forecast P k) ^ 2 ≤ 1 := by nlinarith
  have e : z B P up k ^ 2 =
      (sg up * sg up) * ((ι B.r k * ι B.r k) * (ι B.y k - B.forecast P k) ^ 2) := by
    unfold z
    ring
  rw [e, sg_mul_self, ι_sq, one_mul]
  nlinarith

theorem Hyp.z_ge (h : B.Hyp P DP) (up : Bool) (k : ℕ) : -1 ≤ z B P up k := by
  have h1 := h.z_sq_le up k
  have h2 := ι_le_one B.r k
  nlinarith [sq_nonneg (z B P up k + 1)]

/-- The unit gain in any world is at least `−3`. -/
theorem Hyp.gain_world_ge (h : B.Hyp P DP) (up : Bool) (v : PCWorld) (k : ℕ) :
    -3 ≤ gain up (B.a P k) (B.b P k) (B.η k) (v.payout (B.φ k ⋏ B.ψ k)) (v.payout (B.ψ k)) := by
  rw [payout_and]
  have hc0 := h.forecast_nonneg k
  have hc1 := forecast_le_one B P k
  obtain ⟨hw0, hw1⟩ := payout_mem_Icc v (B.ψ k)
  obtain ⟨hf0, hf1⟩ := payout_mem_Icc v (B.φ k)
  have hg := gain_ge up (wφ := v.payout (B.φ k)) (h.price_nonneg k).1 (h.price_nonneg k).2
    (B.ηr_pos k) hw0 hf1
  have hη1 := B.ηr_le_one k
  have hprod : -1 ≤ sg up * (v.payout (B.ψ k) * (v.payout (B.φ k) - B.forecast P k)) := by
    cases up
    · simp only [sg, Bool.false_eq_true, if_false]
      nlinarith [mul_nonneg hw0 hf0, mul_nonneg hw0 (sub_nonneg.2 hc1),
        mul_nonneg (sub_nonneg.2 hw1) hf0, mul_nonneg hw0 hc0]
    · simp only [sg, if_true]
      nlinarith [mul_nonneg hw0 hf0, mul_nonneg hw0 (sub_nonneg.2 hc1),
        mul_nonneg (sub_nonneg.2 hw1) hc0, mul_nonneg hw0 hc0]
  unfold forecast at hprod
  linarith

theorem Hyp.rgain_ge_neg_three (h : B.Hyp P DP) (up : Bool) (k : ℕ) : -3 ≤ B.rgain P up k := by
  have h1 := h.rgain_ge up k
  have h2 := h.z_ge up k
  have h3 := B.ηr_le_one k
  linarith

theorem Hyp.wealth_pos (h : B.Hyp P DP) (up : Bool) {ε : ℚ} (hε : 0 < ε) (hε' : ε ≤ 1 / 6)
    (k : ℕ) : 0 < B.wealth P up ε k := by
  induction k with
  | zero => simp [wealth]
  | succ k ih =>
      have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
      have hεr' : (ε : ℝ) ≤ 1 / 6 := cast_le_sixth hε'
      have h1 := h.rgain_ge_neg_three up k
      have h2 : 0 < 1 + (ε : ℝ) * B.rgain P up k := by nlinarith
      simp only [wealth]
      exact mul_pos ih h2

/-- **Net worth in a consistent world**: nothing before the first forecast day; afterwards the
settled wealth less one, plus the stake of the last episode forecast times its unit gain in
that world. -/
theorem Hyp.netWorth_decomp (h : B.Hyp P DP) (up : Bool) (ε : ℚ) {v : PCWorld} {n : ℕ}
    (hv : v.ConsistentWith (DP.D n)) :
    (B.epi n = 0 ∧ (B.calledOff up ε).netWorth P v n = 0) ∨
      ∃ m, B.epi n = m + 1 ∧ (B.calledOff up ε).netWorth P v n =
        (B.wealth P up ε m - 1) + (ε : ℝ) * B.wealth P up ε m *
          gain up (B.a P m) (B.b P m) (B.η m) (v.payout (B.φ m ⋏ B.ψ m)) (v.payout (B.ψ m)) := by
  rw [B.netWorth_eq P up ε v n]
  rcases Nat.eq_zero_or_eq_succ_pred (B.epi n) with h0 | h0
  · left
    rw [h0]
    exact ⟨rfl, by simp⟩
  · right
    refine ⟨B.epi n - 1, h0, ?_⟩
    rw [h0, Finset.sum_range_succ, ← B.wealth_sum P up ε]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k + 1 < B.epi n := by
      have := Finset.mem_range.1 hk
      omega
    have hdn : B.d (k + 1) ≤ n := (B.lt_epi_iff n (k + 1)).1 hk'
    have hv' : v.ConsistentWith (DP.D (B.d (k + 1))) := fun χ hχ => hv χ (DP.mono_le hdn hχ)
    rw [h.payout_cond hv', h.payout_joint hv']
    rfl

/-- The plausible assessments of a called-off trader are at least `−1`. -/
theorem Hyp.bddBelow (h : B.Hyp P DP) (up : Bool) {ε : ℚ} (hε : 0 < ε) (hε' : ε ≤ 1 / 6) :
    BddBelow ((B.calledOff up ε).plausibleAssessments P DP) := by
  refine ⟨-1, ?_⟩
  rintro x ⟨n, v, hv, rfl⟩
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hεr' : (ε : ℝ) ≤ 1 / 6 := cast_le_sixth hε'
  rcases h.netWorth_decomp up ε hv with ⟨_, h0⟩ | ⟨m, _, hm⟩
  · rw [h0]
    norm_num
  · rw [hm]
    have hW := h.wealth_pos up hε hε' m
    have hg := h.gain_world_ge up v m
    nlinarith [mul_nonneg (mul_nonneg hεr.le hW.le) (by linarith : (0:ℝ) ≤
      gain up (B.a P m) (B.b P m) (B.η m) (v.payout (B.φ m ⋏ B.ψ m)) (v.payout (B.ψ m)) + 3),
      mul_nonneg (sub_nonneg.2 hεr') hW.le]

/-- **If the trader does not exploit the market, its settled wealth is bounded.** -/
theorem Hyp.wealth_bdd (h : B.Hyp P DP) (up : Bool) {ε : ℚ} (hε : 0 < ε) (hε' : ε ≤ 1 / 6)
    (hne : ¬ (B.calledOff up ε).Exploits P DP) : ∃ C : ℝ, ∀ m, B.wealth P up ε m ≤ C := by
  have habove : BddAbove ((B.calledOff up ε).plausibleAssessments P DP) := by
    by_contra hc
    exact hne ⟨h.bddBelow up hε hε', hc⟩
  obtain ⟨C, hC⟩ := habove
  refine ⟨2 * (C + 1), fun m => ?_⟩
  obtain ⟨v, hv⟩ := h.consistent (B.d m)
  have hx : (B.calledOff up ε).netWorth P v (B.d m) ≤ C := hC ⟨B.d m, v, hv, rfl⟩
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hεr' : (ε : ℝ) ≤ 1 / 6 := cast_le_sixth hε'
  rcases h.netWorth_decomp up ε hv with ⟨h0, _⟩ | ⟨m', hm', hm⟩
  · rw [B.epi_at] at h0
    omega
  · rw [B.epi_at] at hm'
    have hmm : m' = m := by omega
    subst hmm
    rw [hm] at hx
    have hW := h.wealth_pos up hε hε' m'
    have hg := h.gain_world_ge up v m'
    nlinarith [mul_nonneg (mul_nonneg hεr.le hW.le) (by linarith : (0:ℝ) ≤
      gain up (B.a P m') (B.b P m') (B.η m') (v.payout (B.φ m' ⋏ B.ψ m'))
        (v.payout (B.ψ m')) + 3),
      mul_nonneg (sub_nonneg.2 hεr') hW.le]

/-- Settled wealth is at least the exponential of the sum of first- and second-order terms. -/
theorem Hyp.exp_le_wealth (h : B.Hyp P DP) (up : Bool) {ε : ℚ} (hε : 0 < ε) (hε' : ε ≤ 1 / 6)
    (m : ℕ) : Real.exp (∑ k ∈ Finset.range m,
        ((ε : ℝ) * (z B P up k - 2 * (B.η k : ℝ)) -
          2 * ((ε : ℝ) * (z B P up k - 2 * (B.η k : ℝ))) ^ 2)) ≤ B.wealth P up ε m := by
  induction m with
  | zero => simp [wealth]
  | succ m ih =>
      have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
      have hεr' : (ε : ℝ) ≤ 1 / 6 := cast_le_sixth hε'
      have hu : -3 ≤ z B P up m - 2 * (B.η m : ℝ) := by
        have := h.z_ge up m
        have := B.ηr_le_one m
        linarith
      have ht : -(1 / 2) ≤ (ε : ℝ) * (z B P up m - 2 * (B.η m : ℝ)) := by nlinarith
      have h1 := exp_lower ht
      have h2 : 1 + (ε : ℝ) * (z B P up m - 2 * (B.η m : ℝ)) ≤
          1 + (ε : ℝ) * B.rgain P up m := by
        have := mul_le_mul_of_nonneg_left (h.rgain_ge up m) hεr.le
        linarith
      rw [Finset.sum_range_succ, Real.exp_add]
      simp only [wealth]
      exact mul_le_mul ih (h1.trans h2) (Real.exp_pos _).le
        (h.wealth_pos up hε hε' m).le

/-- **The wealth bound, in sums**: if the trader does not exploit the market, `ε` times the
sum of the signed forecast errors over the realised occasions before `m` is at most a constant
plus `4 ε²` times their number. -/
theorem Hyp.sum_le (h : B.Hyp P DP) (up : Bool) {ε : ℚ} (hε : 0 < ε) (hε' : ε ≤ 1 / 6)
    (hne : ¬ (B.calledOff up ε).Exploits P DP) :
    ∃ C : ℝ, ∀ m, (ε : ℝ) * ∑ k ∈ Finset.range m, z B P up k ≤
      C + 4 * (ε : ℝ) ^ 2 * cnt B.r m := by
  obtain ⟨W, hW⟩ := h.wealth_bdd up hε hε' hne
  obtain ⟨H, hH⟩ := h.floor_summable
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hW1 : 1 ≤ W := by
    have := hW 0
    simpa [wealth] using this
  refine ⟨Real.log W + (2 * (ε : ℝ) + 16 * (ε : ℝ) ^ 2) * max H 0, fun m => ?_⟩
  have hexp := (h.exp_le_wealth up hε hε' m).trans (hW m)
  have hlog : ∑ k ∈ Finset.range m,
        ((ε : ℝ) * (z B P up k - 2 * (B.η k : ℝ)) -
          2 * ((ε : ℝ) * (z B P up k - 2 * (B.η k : ℝ))) ^ 2) ≤ Real.log W := by
    have := Real.log_le_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at this
  have hterm : ∀ k ∈ Finset.range m,
      (ε : ℝ) * z B P up k - 4 * (ε : ℝ) ^ 2 * ι B.r k -
          (2 * (ε : ℝ) + 16 * (ε : ℝ) ^ 2) * (B.η k : ℝ) ≤
        (ε : ℝ) * (z B P up k - 2 * (B.η k : ℝ)) -
          2 * ((ε : ℝ) * (z B P up k - 2 * (B.η k : ℝ))) ^ 2 := by
    intro k _
    have hz2 := h.z_sq_le up k
    have hη0 := (B.ηr_pos k).le
    have hη1 := B.ηr_le_one k
    have hηsq : (B.η k : ℝ) ^ 2 ≤ (B.η k : ℝ) := by nlinarith
    have h1 : (z B P up k - 2 * (B.η k : ℝ)) ^ 2 ≤ 2 * ι B.r k + 8 * (B.η k : ℝ) := by
      nlinarith [sq_nonneg (z B P up k + 2 * (B.η k : ℝ))]
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (ε : ℝ))
    have e : ((ε : ℝ) * (z B P up k - 2 * (B.η k : ℝ))) ^ 2 =
        (ε : ℝ) ^ 2 * (z B P up k - 2 * (B.η k : ℝ)) ^ 2 := by ring
    rw [e]
    linarith
  have hsum := Finset.sum_le_sum hterm
  have hsplit : ∑ k ∈ Finset.range m, ((ε : ℝ) * z B P up k - 4 * (ε : ℝ) ^ 2 * ι B.r k -
          (2 * (ε : ℝ) + 16 * (ε : ℝ) ^ 2) * (B.η k : ℝ)) =
      (ε : ℝ) * ∑ k ∈ Finset.range m, z B P up k - 4 * (ε : ℝ) ^ 2 * cnt B.r m -
        (2 * (ε : ℝ) + 16 * (ε : ℝ) ^ 2) * ∑ k ∈ Finset.range m, (B.η k : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
    rfl
  rw [hsplit] at hsum
  have hHm : ∑ k ∈ Finset.range m, (B.η k : ℝ) ≤ max H 0 := (hH m).trans (le_max_left _ _)
  have hcoef : 0 ≤ 2 * (ε : ℝ) + 16 * (ε : ℝ) ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hHm hcoef
  linarith

theorem savg_eq (B : Bet) (P : History) (up : Bool) (n : ℕ) :
    savg B.r (fun k => sg up * (ι B.y k - B.forecast P k)) n =
      (∑ k ∈ Finset.range n, z B P up k) / cnt B.r n := by
  unfold savg avg cnt
  congr 1
  exact Finset.sum_congr rfl fun k _ => by unfold z; ring

/-- **The called-off-bet lemma at one stake fraction.**  If the called-off trader of side `up`
and fraction `ε` does not exploit the market, the average of the signed forecast error over
the realised occasions has `limsup ≤ 4 ε`. -/
theorem bias_le_eps (h : B.Hyp P DP) (up : Bool) {ε : ℚ} (hε : 0 < ε) (hε' : ε ≤ 1 / 6)
    (hne : ¬ (B.calledOff up ε).Exploits P DP) :
    LimsupLE (savg B.r (fun k => sg up * (ι B.y k - B.forecast P k))) (4 * (ε : ℝ)) := by
  obtain ⟨C, hC⟩ := h.sum_le up hε hε' hne
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  intro γ hγ
  obtain ⟨N₀, hN₀⟩ := h.diverges (max 1 (C / ((ε : ℝ) * γ)))
  refine ⟨N₀, fun K hK => ?_⟩
  have hcnt := hN₀ K hK
  have hcnt1 : 1 ≤ cnt B.r K := (le_max_left _ _).trans hcnt
  have hcnt0 : 0 < cnt B.r K := by linarith
  have hCle : C ≤ cnt B.r K * ((ε : ℝ) * γ) :=
    (div_le_iff₀ (mul_pos hεr hγ)).1 ((le_max_right _ _).trans hcnt)
  rw [savg_eq, div_le_iff₀ hcnt0]
  have h1 := hC K
  have h2 : (ε : ℝ) * ∑ k ∈ Finset.range K, z B P up k ≤
      (ε : ℝ) * ((4 * (ε : ℝ) + γ) * cnt B.r K) := by nlinarith
  exact le_of_mul_le_mul_left h2 hεr

/-- **The called-off-bet lemma, one side.**  If no called-off trader of side `up` with rational
stake fraction in `(0, 1/6]` exploits the market, the average of the signed forecast error
over the realised occasions has `limsup ≤ 0`. -/
theorem bias_le (h : B.Hyp P DP) (up : Bool)
    (hne : ∀ ε : ℚ, 0 < ε → ε ≤ 1 / 6 → ¬ (B.calledOff up ε).Exploits P DP) :
    LimsupLE (savg B.r (fun k => sg up * (ι B.y k - B.forecast P k))) 0 := by
  intro γ hγ
  obtain ⟨q, hq0, hq1⟩ := exists_rat_btwn (show (0 : ℝ) < min (1 / 6) (γ / 8) from
    lt_min (by norm_num) (by linarith))
  have hq0' : (0 : ℚ) < q := by exact_mod_cast hq0
  have hq6 : (q : ℝ) ≤ 1 / 6 := (hq1.trans_le (min_le_left _ _)).le
  have hq6' : q ≤ 1 / 6 := by
    have h6 : (6 : ℝ) * (q : ℝ) ≤ 1 := by linarith
    have h6' : 6 * q ≤ 1 := by exact_mod_cast h6
    linarith
  have hq8 : (q : ℝ) < γ / 8 := hq1.trans_le (min_le_right _ _)
  obtain ⟨N₀, hN₀⟩ := bias_le_eps h up hq0' hq6' (hne q hq0' hq6') (γ / 2) (by linarith)
  exact ⟨N₀, fun K hK => by have := hN₀ K hK; linarith⟩

/-- **The called-off-bet lemma.**  Under `Hyp`, if no called-off trader of either side with
rational stake fraction in `(0, 1/6]` exploits the market, then over the realised occasions
the average of `1_{φ k} − forecast k` has `limsup ≤ 0` and the average of
`forecast k − 1_{φ k}` has `limsup ≤ 0` (the first average has `liminf ≥ 0`). -/
theorem unbiased (h : B.Hyp P DP)
    (hne : ∀ (up : Bool) (ε : ℚ), 0 < ε → ε ≤ 1 / 6 → ¬ (B.calledOff up ε).Exploits P DP) :
    LimsupLE (savg B.r (fun k => ι B.y k - B.forecast P k)) 0 ∧
      LimsupLE (savg B.r (fun k => B.forecast P k - ι B.y k)) 0 := by
  have h1 := bias_le h true (hne true)
  have h2 := bias_le h false (hne false)
  constructor
  · have e : (fun k => sg true * (ι B.y k - B.forecast P k)) =
        fun k => ι B.y k - B.forecast P k := by
      funext k
      simp [sg]
    rwa [e] at h1
  · have e : (fun k => sg false * (ι B.y k - B.forecast P k)) =
        fun k => B.forecast P k - ι B.y k := by
      funext k
      simp [sg]
    rwa [e] at h2

/-- **For a logical inductor** the price hypothesis holds and the no-exploitation hypothesis
reduces to the traders being efficiently computable.  That reduction (`hec`) is not discharged
here and this statement has no inhabitation witness. -/
theorem unbiased_of_inductor [hLI : IsLogicalInductor P DP]
    (hfloor : ∃ H : ℝ, ∀ n, ∑ k ∈ Finset.range n, (B.η k : ℝ) ≤ H)
    (hsettled : ∀ k (v : PCWorld), v.ConsistentWith (DP.D (B.d (k + 1))) →
      (v.Holds (B.ψ k) ↔ B.r k = true) ∧
        (v.Holds (B.φ k ⋏ B.ψ k) ↔ (B.y k = true ∧ B.r k = true)))
    (hcons : ∀ n, ∃ v : PCWorld, v.ConsistentWith (DP.D n))
    (hdiv : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt B.r n)
    (hec : ∀ (up : Bool) (ε : ℚ), 0 < ε → ε ≤ 1 / 6 →
      EfficientlyComputable (B.calledOff up ε)) :
    LimsupLE (savg B.r (fun k => ι B.y k - B.forecast P k)) 0 ∧
      LimsupLE (savg B.r (fun k => B.forecast P k - ι B.y k)) 0 :=
  unbiased
    ⟨hfloor, fun _ => ⟨(hLI.marketComputable.1 _ _).1, (hLI.marketComputable.1 _ _).1⟩,
      hsettled, hcons, hdiv⟩
    (fun up ε h1 h2 => hLI.noExploit _ (hec up ε h1 h2))

end Bet

/-! ## A witness: conditions realised at the powers of two -/

namespace Witness

/-- Whether `k` is a power of two. -/
def pow2 (k : ℕ) : Bool := decide (2 ^ Nat.log 2 k = k)

theorem pow2_pow (j : ℕ) : pow2 (2 ^ j) = true := by
  unfold pow2
  rw [Nat.log_pow (by norm_num : 1 < 2)]
  simp

/-- The bet: day `k` is the forecast day of episode `k`; the condition is atom `k`, realised
exactly at the powers of two; the target is `⊤`; the floor is `2⁻⁽ᵏ⁺¹⁾`. -/
def bet : Bet where
  d := id
  φ := fun _ => ⊤
  ψ := fun k => LO.Propositional.Formula.atom k
  η := fun k => (1 / 2) ^ (k + 1)
  r := pow2
  y := fun _ => true
  d_strictMono := strictMono_id
  η_pos := fun k => by positivity
  η_le_one := fun k => pow_le_one₀ (by norm_num) (by norm_num)

/-- The realised world. -/
def world : PCWorld := fun k => pow2 k = true

/-- The market that prices every sentence at its truth value in the realised world. -/
noncomputable def market : History := fun _ χ => world.payout χ

/-- The literal the deductive process reveals about episode `k`. -/
def revealed (k : ℕ) : Sentence :=
  if pow2 k = true then LO.Propositional.Formula.atom k else ∼(LO.Propositional.Formula.atom k)

/-- The deductive process: by day `n`, the literals of the episodes before `n`. -/
def process : DeductiveProcess where
  D := fun n => (Finset.range n).image revealed
  mono := fun n => Finset.image_subset_image (Finset.range_mono (Nat.le_succ n))

theorem holds_atom_of_consistent {v : PCWorld} {n k : ℕ} (hv : v.ConsistentWith (process.D n))
    (hk : k < n) : v.Holds (LO.Propositional.Formula.atom k) ↔ pow2 k = true := by
  have hmem : revealed k ∈ process.D n := Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, rfl⟩
  have hl := hv _ hmem
  unfold revealed at hl
  by_cases hp : pow2 k = true
  · rw [if_pos hp] at hl
    exact ⟨fun _ => hp, fun _ => hl⟩
  · rw [if_neg hp] at hl
    rw [PCWorld.holds_neg] at hl
    exact ⟨fun hh => absurd hh hl, fun hh => absurd hh hp⟩

theorem world_consistent (n : ℕ) : world.ConsistentWith (process.D n) := by
  intro χ hχ
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hχ
  unfold revealed
  by_cases hp : pow2 k = true
  · rw [if_pos hp]
    exact hp
  · rw [if_neg hp, PCWorld.holds_neg]
    exact hp

theorem floor_sum (n : ℕ) :
    ∑ k ∈ Finset.range n, ((bet.η k : ℚ) : ℝ) = 1 - (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [bet]
      push_cast
      ring

/-- The realised count before `2 ^ j` is at least `j`. -/
theorem le_count (j : ℕ) : (j : ℝ) ≤ cnt pow2 (2 ^ j) := by
  rw [cnt_eq_card]
  have hinj : Set.InjOn (fun i : ℕ => 2 ^ i) (Finset.range j : Set ℕ) :=
    fun x _ y _ hxy => Nat.pow_right_injective (le_refl 2) hxy
  have hmaps : ∀ i ∈ Finset.range j,
      (fun i : ℕ => 2 ^ i) i ∈ (Finset.range (2 ^ j)).filter fun k => pow2 k = true := by
    intro i hi
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2
      (Nat.pow_lt_pow_right (by norm_num) (Finset.mem_range.1 hi)), pow2_pow i⟩
  have := Finset.card_le_card_of_injOn (fun i : ℕ => 2 ^ i) hmaps hinj
  rw [Finset.card_range] at this
  exact_mod_cast this

/-- **Density zero**: the realised count before `n` is at most `Nat.log 2 n + 1`. -/
theorem count_le_log (n : ℕ) : cnt pow2 n ≤ (Nat.log 2 n : ℝ) + 1 := by
  rw [cnt_eq_card]
  have hinj : Set.InjOn (Nat.log 2)
      (((Finset.range n).filter fun k => pow2 k = true : Finset ℕ) : Set ℕ) := by
    intro x hx y hy hxy
    have hx' : 2 ^ Nat.log 2 x = x := by
      have := (Finset.mem_filter.1 hx).2
      simpa [pow2] using this
    have hy' : 2 ^ Nat.log 2 y = y := by
      have := (Finset.mem_filter.1 hy).2
      simpa [pow2] using this
    have hxy' : Nat.log 2 x = Nat.log 2 y := hxy
    rw [← hx', ← hy', hxy']
  have hmaps : ∀ k ∈ (Finset.range n).filter fun k => pow2 k = true,
      Nat.log 2 k ∈ Finset.range (Nat.log 2 n + 1) := by
    intro k hk
    exact Finset.mem_range.2 (Nat.lt_succ_of_le
      (Nat.log_mono_right (Finset.mem_range.1 (Finset.mem_filter.1 hk).1).le))
  have := Finset.card_le_card_of_injOn (Nat.log 2) hmaps hinj
  rw [Finset.card_range] at this
  exact_mod_cast this

theorem cnt_mono (s : ℕ → Bool) {m n : ℕ} (h : m ≤ n) : cnt s m ≤ cnt s n := by
  unfold cnt M
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun k _ _ => ι_nonneg s k

/-- **The witness inhabits the hypotheses.** -/
theorem hyp : bet.Hyp market process where
  floor_summable := ⟨1, fun n => by
    rw [floor_sum]
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
    linarith⟩
  price_nonneg := fun k => ⟨(payout_mem_Icc world _).1, (payout_mem_Icc world _).1⟩
  settled := fun k v hv => by
    have h1 : v.Holds (LO.Propositional.Formula.atom k) ↔ pow2 k = true :=
      holds_atom_of_consistent hv (Nat.lt_succ_self k)
    refine ⟨h1, ?_⟩
    show v.Holds (⊤ ⋏ LO.Propositional.Formula.atom k) ↔ (true = true ∧ pow2 k = true)
    rw [PCWorld.holds_and]
    exact ⟨fun hh => ⟨rfl, h1.1 hh.2⟩, fun hh => ⟨PCWorld.holds_top v, h1.2 hh.2⟩⟩
  consistent := fun n => ⟨world, world_consistent n⟩
  diverges := fun C => by
    refine ⟨2 ^ ⌈C⌉₊, fun n hn => ?_⟩
    exact (Nat.le_ceil C).trans ((le_count ⌈C⌉₊).trans (cnt_mono pow2 hn))

/-- On the witness every realised unit gain is zero: the market prices the realised world. -/
theorem rgain_zero (up : Bool) (k : ℕ) : bet.rgain market up k = 0 := by
  have hv := world_consistent (bet.d (k + 1))
  have h1 : bet.a market k = ι bet.r k * ι bet.y k := hyp.payout_joint hv
  have h2 : bet.b market k = ι bet.r k := hyp.payout_cond hv
  unfold Bet.rgain
  rw [h1, h2]
  exact gain_self up _ _ _

theorem wealth_one (up : Bool) (ε : ℚ) (k : ℕ) : bet.wealth market up ε k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [Bet.wealth, ih, rgain_zero]
      ring

/-- **On the witness no called-off trader exploits the market.** -/
theorem not_exploits (up : Bool) (ε : ℚ) (hε : 0 < ε) (hε' : ε ≤ 1 / 6) :
    ¬ (bet.calledOff up ε).Exploits market process := by
  rintro ⟨_, hnot⟩
  apply hnot
  refine ⟨1, ?_⟩
  rintro x ⟨n, v, hv, rfl⟩
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hεr' : (ε : ℝ) ≤ 1 / 6 := cast_le_sixth hε'
  rcases hyp.netWorth_decomp up ε hv with ⟨_, h0⟩ | ⟨m, _, hm⟩
  · rw [h0]
    norm_num
  · rw [hm, wealth_one]
    obtain ⟨ha0, ha1⟩ := payout_mem_Icc world (bet.φ m ⋏ bet.ψ m)
    obtain ⟨hb0, hb1⟩ := payout_mem_Icc world (bet.ψ m)
    obtain ⟨h10, h11⟩ := payout_mem_Icc v (bet.φ m ⋏ bet.ψ m)
    obtain ⟨h20, h21⟩ := payout_mem_Icc v (bet.ψ m)
    have hg : gain up (bet.a market m) (bet.b market m) (bet.η m)
        (v.payout (bet.φ m ⋏ bet.ψ m)) (v.payout (bet.ψ m)) ≤ 2 :=
      gain_le_two up (bet.ηr_pos m) ha0 ha1 hb0 hb1 h10 h11 h20 h21
    nlinarith

/-- **The lemma on the witness.** -/
theorem unbiased :
    LimsupLE (savg bet.r (fun k => ι bet.y k - bet.forecast market k)) 0 ∧
      LimsupLE (savg bet.r (fun k => bet.forecast market k - ι bet.y k)) 0 :=
  Bet.unbiased hyp not_exploits

end Witness

end Workspace.Deference.Contrib.CalledOffBet

#print axioms Workspace.Deference.Contrib.CalledOffBet.fc
#print axioms Workspace.Deference.Contrib.CalledOffBet.gt
#print axioms Workspace.Deference.Contrib.CalledOffBet.sg
#print axioms Workspace.Deference.Contrib.CalledOffBet.gain
#print axioms Workspace.Deference.Contrib.CalledOffBet.fc_nonneg
#print axioms Workspace.Deference.Contrib.CalledOffBet.fc_le_one
#print axioms Workspace.Deference.Contrib.CalledOffBet.gt_nonneg
#print axioms Workspace.Deference.Contrib.CalledOffBet.gt_le_one
#print axioms Workspace.Deference.Contrib.CalledOffBet.fc_of_le
#print axioms Workspace.Deference.Contrib.CalledOffBet.fc_of_ge
#print axioms Workspace.Deference.Contrib.CalledOffBet.gt_of_le
#print axioms Workspace.Deference.Contrib.CalledOffBet.sg_mul_self
#print axioms Workspace.Deference.Contrib.CalledOffBet.cost_bounds
#print axioms Workspace.Deference.Contrib.CalledOffBet.gate_cost
#print axioms Workspace.Deference.Contrib.CalledOffBet.gain_down_eq
#print axioms Workspace.Deference.Contrib.CalledOffBet.gain_up_eq
#print axioms Workspace.Deference.Contrib.CalledOffBet.payoff_identity
#print axioms Workspace.Deference.Contrib.CalledOffBet.gain_ge
#print axioms Workspace.Deference.Contrib.CalledOffBet.gain_self
#print axioms Workspace.Deference.Contrib.CalledOffBet.gain_le_two
#print axioms Workspace.Deference.Contrib.CalledOffBet.exp_lower
#print axioms Workspace.Deference.Contrib.CalledOffBet.eNeg
#print axioms Workspace.Deference.Contrib.CalledOffBet.eSub
#print axioms Workspace.Deference.Contrib.CalledOffBet.eMin
#print axioms Workspace.Deference.Contrib.CalledOffBet.d_price
#print axioms Workspace.Deference.Contrib.CalledOffBet.d_const
#print axioms Workspace.Deference.Contrib.CalledOffBet.d_add
#print axioms Workspace.Deference.Contrib.CalledOffBet.d_mul
#print axioms Workspace.Deference.Contrib.CalledOffBet.d_max
#print axioms Workspace.Deference.Contrib.CalledOffBet.d_recip
#print axioms Workspace.Deference.Contrib.CalledOffBet.d_neg
#print axioms Workspace.Deference.Contrib.CalledOffBet.d_sub
#print axioms Workspace.Deference.Contrib.CalledOffBet.d_min
#print axioms Workspace.Deference.Contrib.CalledOffBet.rk_price
#print axioms Workspace.Deference.Contrib.CalledOffBet.rk_const
#print axioms Workspace.Deference.Contrib.CalledOffBet.rk_add
#print axioms Workspace.Deference.Contrib.CalledOffBet.rk_mul
#print axioms Workspace.Deference.Contrib.CalledOffBet.rk_max
#print axioms Workspace.Deference.Contrib.CalledOffBet.rk_recip
#print axioms Workspace.Deference.Contrib.CalledOffBet.rk_neg
#print axioms Workspace.Deference.Contrib.CalledOffBet.rk_sub
#print axioms Workspace.Deference.Contrib.CalledOffBet.rk_min
#print axioms Workspace.Deference.Contrib.CalledOffBet.recip_floor
#print axioms Workspace.Deference.Contrib.CalledOffBet.cast_le_sixth
#print axioms Workspace.Deference.Contrib.CalledOffBet.qi
#print axioms Workspace.Deference.Contrib.CalledOffBet.qi_cast
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.le_d
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.ηr_pos
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.ηr_le_one
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.eA
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.eB
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.eFc
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.eGt
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.eGain
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.eWealth
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.trades
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.rank_eFc
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.rank_eGt
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.rank_eGain
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.rank_eWealth
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.rank_trades
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.calledOff
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.strat_at
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.strat_off
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.a
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.b
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.forecast
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.rgain
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.wealth
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.den_eFc
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.den_eGt
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.den_eGain
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.den_eWealth
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.value_at
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.value_off
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.epi
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.epi_spec
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.lt_epi_iff
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.epi_at
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.netWorth_eq
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.wealth_sum
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.payout_and
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.Hyp
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.Hyp.payout_cond
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.Hyp.payout_joint
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.ι_le_one
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.ι_sq
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.z
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.Hyp.forecast_nonneg
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.forecast_le_one
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.Hyp.rgain_ge
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.Hyp.z_sq_le
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.Hyp.z_ge
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.Hyp.gain_world_ge
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.Hyp.rgain_ge_neg_three
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.Hyp.wealth_pos
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.Hyp.netWorth_decomp
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.Hyp.bddBelow
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.Hyp.wealth_bdd
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.Hyp.exp_le_wealth
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.Hyp.sum_le
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.savg_eq
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.bias_le_eps
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.bias_le
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.unbiased
#print axioms Workspace.Deference.Contrib.CalledOffBet.Bet.unbiased_of_inductor
#print axioms Workspace.Deference.Contrib.CalledOffBet.Witness.pow2
#print axioms Workspace.Deference.Contrib.CalledOffBet.Witness.pow2_pow
#print axioms Workspace.Deference.Contrib.CalledOffBet.Witness.bet
#print axioms Workspace.Deference.Contrib.CalledOffBet.Witness.world
#print axioms Workspace.Deference.Contrib.CalledOffBet.Witness.market
#print axioms Workspace.Deference.Contrib.CalledOffBet.Witness.revealed
#print axioms Workspace.Deference.Contrib.CalledOffBet.Witness.process
#print axioms Workspace.Deference.Contrib.CalledOffBet.Witness.holds_atom_of_consistent
#print axioms Workspace.Deference.Contrib.CalledOffBet.Witness.world_consistent
#print axioms Workspace.Deference.Contrib.CalledOffBet.Witness.floor_sum
#print axioms Workspace.Deference.Contrib.CalledOffBet.Witness.le_count
#print axioms Workspace.Deference.Contrib.CalledOffBet.Witness.count_le_log
#print axioms Workspace.Deference.Contrib.CalledOffBet.Witness.cnt_mono
#print axioms Workspace.Deference.Contrib.CalledOffBet.Witness.hyp
#print axioms Workspace.Deference.Contrib.CalledOffBet.Witness.rgain_zero
#print axioms Workspace.Deference.Contrib.CalledOffBet.Witness.wealth_one
#print axioms Workspace.Deference.Contrib.CalledOffBet.Witness.not_exploits
#print axioms Workspace.Deference.Contrib.CalledOffBet.Witness.unbiased
