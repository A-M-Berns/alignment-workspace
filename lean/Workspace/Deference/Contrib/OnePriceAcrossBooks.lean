/-
# One price across books: the transfer bound

Round `prompts/2027-01-02-one-price-across-books/`.  The statement, with what it rests on and
what it does not give, is
`projects/normativity/legitimacy/rounds/2027-01-02-one-price-across-books/STATEMENT.md`.

Occasion `k` has a settled quantity `y k`, her price `Q k` after his conduct, his price `X k`
and a stake `a k`.  The **leakage** of an occasion is `leak (a k) (X k - Q k)`, the gain of a
trader who holds his price and takes the stake `-a k` at hers, where that is positive.

**The deterministic core** (`abs_mul_abs_eq`, `core_identity`, `transfer_le`).  For any real
sequences, the exposure-weighted disagreement `∑ |a k| * |X k - Q k|` is the stake's profit at
her prices, less its profit at his, plus twice the leakage; and any stakes `s` with
`|s k| ≤ Mc * |a k|` earn at her prices what they earn at his up to `Mc` times that sum.

**The stake** (`pw`, `stake`, `stake_abs`, `abs_stake_le_one`, `leak_stake_le`,
`stake_of_ge`).  `stake δ d` is `d / δ` cut to `[-1, 1]`, written as a difference of two
weights in `[0, 1]`; its leakage is at most `δ⁻¹` times the leakage of `d`.

**Assembled** (`subLin_mass_mono`, `subLin_scale`, `subLin_const_mul`, `subLin_sum`,
`assembled`, `assembled_recorded`, `transfer_subLin`).  From the two residual bounds in the
`WeightedBet.SubLin` form and a bound on the leakage: the disagreement less twice the leakage
bound is `SubLin`; with no bound on her residual, the disagreement less her residual is; and a
strategy of bounded exposure whose profit at his prices is `SubLin` has profit at hers `SubLin`
up to the leakage bound.

**Her residual** (`Wp`, `Wm`, `rank_Wp`, `rank_Wm`, `den_Wp`, `den_Wm`, `Wp_mem`, `Wm_mem`,
`aex`, `wside`, `her_resid`).  Two families of her market, `T` forecast after his conduct and
`Tb` before it.  The weights `min 1 ((Q - p⁻)₊ / δ)` and `min 1 ((p⁻ - Q)₊ / δ)` are features of
rank at most the later forecast day with values in `[0, 1]`; if no weighted account trader of
`T` with either weight, on either side, exploits her market, the stake's profit at her prices is
`SubLin` in both directions against the stake's mass.  From `WeightedBet.wsum_le`: no mesh
hypothesis, the settled quantity being the threshold average `T.Ym`.

**His residual** (`cell_side`, `cell_pm`, `sum_cells`, `his_resid`).  Finitely many cells, a
family of his market per cell realised exactly on the sampled occasions whose cell it is, and a
stake that is a function of the cell.  If no account trader of any cell exploits his market, the
stake's profit at his prices is `SubLin` in both directions.  From
`CalledOffLearner.TBet.Hyp.sum_le` on each cell; `menu_unbiased` is not used, and no cell need
occur infinitely often.

**The transfer bound** (`one_price_any_principal`, `mis`, `one_price`).  With nothing assumed
of her: the recorded disagreement, less the stake's recorded profit at her readings, less twice
the leakage, is `SubLin`.  For a principal whose market is not exploited by the weighted
traders: the recorded disagreement, less twice the leakage and the mismatch between the record
and her exact prices, is `SubLin`.

**That the hypotheses on her market can be met** (`hyp_of_market`, `exists_her_market`,
`exists_her_side`).  For any deductive process on which the family settles there is a market
with prices in `[0, 1]` that no weighted account trader of either weight exploits
(`FirmOverTraders.exists_market` over the countable family).

**A witness** (`Wit1`).  `Wit1.holds` is `one_price` on the market and process of
`CalledOffLearner.Wit`, with one cell; `Wit1.aex_one`, `Wit1.aex_zero`: her price moves by
`1/2 = δ` at every occasion from `1` on and not at occasion `0`, so the stake is `1` and `0`.

Not here: that any test trader is efficiently computable or a member of a listed class (on
paper, the round's `PROOFS.md`); the guard as a condition on his menu, and that a cell he prices
below the floor occurs finitely often; a market for him on a record that depends on her prices;
anything with probability; a rate.

Names are provisional (`AGENTS.md` standard 6).
-/
import Workspace.Deference.Contrib.WeightedBet
import Workspace.Deference.Contrib.FirmOverTraders

namespace Workspace.Deference.Contrib.OnePriceAcrossBooks

open LogicalInduction
open Workspace.Deference.Contrib.DesignTheorem (M M_nonneg)
open Workspace.Deference.Contrib.DesignExploration
open Workspace.Deference.Contrib.CalledOffBet
open Workspace.Deference.Contrib.CalledOffLearner
open Workspace.Deference.Contrib.InductorUseful
open Workspace.Deference.Contrib.WeightedBet

/-! ## The deterministic core -/

/-- **The leakage** of a stake `a` at a price gap `e = X - Q`: the gain of the opposite stake
held at his price, where positive. -/
noncomputable def leak (a e : ℝ) : ℝ := max 0 (-(a * e))

theorem leak_nonneg (a e : ℝ) : 0 ≤ leak a e := le_max_left _ _

theorem leak_neg (a e : ℝ) : leak (-a) (-e) = leak a e := by
  unfold leak
  rw [neg_mul_neg]

theorem abs_mul_abs_eq (a e : ℝ) : |a| * |e| = a * e + 2 * leak a e := by
  unfold leak
  rw [← abs_mul]
  rcases le_total 0 (a * e) with h | h
  · rw [abs_of_nonneg h, max_eq_left (by linarith)]
    ring
  · rw [abs_of_nonpos h, max_eq_right (by linarith)]
    ring

/-- **The identity.**  The exposure-weighted disagreement is the stake's profit at her prices,
less its profit at his, plus twice the leakage. -/
theorem core_identity (a y Q X : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, |a k| * |X k - Q k| =
      ∑ k ∈ Finset.range n, a k * (y k - Q k) - ∑ k ∈ Finset.range n, a k * (y k - X k) +
        2 * ∑ k ∈ Finset.range n, leak (a k) (X k - Q k) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [abs_mul_abs_eq]
  ring

/-- **The transfer bound for finite sums.**  Stakes of exposure at most `Mc` times the
witness's earn at her prices what they earn at his, up to `Mc` times the disagreement. -/
theorem transfer_le (s a y Q X : ℕ → ℝ) (Mc : ℝ) (hs : ∀ k, |s k| ≤ Mc * |a k|) (n : ℕ) :
    |∑ k ∈ Finset.range n, s k * (y k - Q k) - ∑ k ∈ Finset.range n, s k * (y k - X k)| ≤
      Mc * ∑ k ∈ Finset.range n, |a k| * |X k - Q k| := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have e : s k * (y k - Q k) - s k * (y k - X k) = s k * (X k - Q k) := by ring
  rw [e, abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hs k) (abs_nonneg _)

/-! ## The stake -/

/-- The weight of an upward move `d` at scale `δ`: `min 1 (d₊ / δ)`. -/
noncomputable def pw (δ d : ℝ) : ℝ := min 1 (δ⁻¹ * max 0 d)

/-- **The stake**: `d / δ` cut to `[-1, 1]`. -/
noncomputable def stake (δ d : ℝ) : ℝ := pw δ d - pw δ (-d)

theorem pw_nonneg {δ : ℝ} (hδ : 0 < δ) (d : ℝ) : 0 ≤ pw δ d :=
  le_min zero_le_one (mul_nonneg (inv_nonneg.2 hδ.le) (le_max_left _ _))

theorem pw_le_one (δ d : ℝ) : pw δ d ≤ 1 := min_le_left _ _

theorem pw_of_nonpos {δ d : ℝ} (hd : d ≤ 0) : pw δ d = 0 := by
  unfold pw
  rw [max_eq_left hd, mul_zero, min_eq_right zero_le_one]

theorem pw_le {δ d : ℝ} (hd : 0 ≤ d) : pw δ d ≤ δ⁻¹ * d := by
  unfold pw
  rw [max_eq_right hd]
  exact min_le_right _ _

theorem stake_abs {δ : ℝ} (hδ : 0 < δ) (d : ℝ) : |stake δ d| = pw δ d + pw δ (-d) := by
  unfold stake
  rcases le_total 0 d with h | h
  · rw [pw_of_nonpos (by linarith : -d ≤ 0), sub_zero, add_zero, abs_of_nonneg (pw_nonneg hδ d)]
  · rw [pw_of_nonpos h, zero_sub, zero_add, abs_neg, abs_of_nonneg (pw_nonneg hδ _)]

theorem abs_stake_le_one {δ : ℝ} (hδ : 0 < δ) (d : ℝ) : |stake δ d| ≤ 1 := by
  rw [stake_abs hδ]
  rcases le_total 0 d with h | h
  · rw [pw_of_nonpos (by linarith : -d ≤ 0), add_zero]
    exact pw_le_one _ _
  · rw [pw_of_nonpos h, zero_add]
    exact pw_le_one _ _

theorem leak_scale {u d e c : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ c * d) (hc : 0 ≤ c) :
    leak u e ≤ c * leak d e := by
  unfold leak
  have hm0 : (0 : ℝ) ≤ max 0 (-(d * e)) := le_max_left _ _
  have hm1 : -(d * e) ≤ max 0 (-(d * e)) := le_max_right _ _
  refine max_le (mul_nonneg hc hm0) ?_
  rcases le_total 0 e with he | he
  · have h1 : 0 ≤ u * e := mul_nonneg hu0 he
    have h2 := mul_nonneg hc hm0
    linarith
  · have h1 : u * (-e) ≤ c * d * (-e) := mul_le_mul_of_nonneg_right hu (by linarith)
    have h2 := mul_le_mul_of_nonneg_left hm1 hc
    nlinarith

/-- **The guard bounds the stake's leakage**: the leakage of the stake is at most `δ⁻¹` times
the leakage of the move itself. -/
theorem leak_stake_le {δ : ℝ} (hδ : 0 < δ) (d e : ℝ) :
    leak (stake δ d) e ≤ δ⁻¹ * leak d e := by
  have hc : (0 : ℝ) ≤ δ⁻¹ := inv_nonneg.2 hδ.le
  unfold stake
  rcases le_total 0 d with h | h
  · rw [pw_of_nonpos (by linarith : -d ≤ 0), sub_zero]
    exact leak_scale (pw_nonneg hδ d) (pw_le h) hc
  · have e1 : leak (-pw δ (-d)) e = leak (pw δ (-d)) (-e) := by
      unfold leak
      congr 1
      ring
    rw [pw_of_nonpos h, zero_sub, e1, ← leak_neg d e]
    exact leak_scale (pw_nonneg hδ _) (pw_le (by linarith : 0 ≤ -d)) hc

theorem stake_of_ge {δ d : ℝ} (hδ : 0 < δ) (h : δ ≤ d) : stake δ d = 1 := by
  have hd : 0 ≤ d := hδ.le.trans h
  unfold stake
  rw [pw_of_nonpos (by linarith : -d ≤ 0), sub_zero]
  unfold pw
  rw [max_eq_right hd]
  refine min_eq_left ?_
  rw [inv_mul_eq_div, one_le_div hδ]
  exact h

theorem stake_zero (δ : ℝ) : stake δ 0 = 0 := by
  unfold stake
  rw [neg_zero, sub_self]

/-! ## From residual bounds to the disagreement -/

theorem subLin_mass_mono {μ ν u : ℕ → ℝ} (h : ∀ k, μ k ≤ ν k) (hu : SubLin μ u) :
    SubLin ν u := by
  intro γ hγ
  obtain ⟨B, hB⟩ := hu γ hγ
  refine ⟨B, fun n => (hB n).trans ?_⟩
  have hM : M μ n ≤ M ν n := by
    unfold M
    exact Finset.sum_le_sum fun k _ => h k
  nlinarith

theorem subLin_scale {μ u : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hu : SubLin μ u) :
    SubLin (fun k => c * μ k) (fun k => c * u k) := by
  intro γ hγ
  obtain ⟨B, hB⟩ := hu γ hγ
  refine ⟨c * B, fun n => ?_⟩
  have e : M (fun k => c * μ k) n = c * M μ n := by
    unfold M
    rw [Finset.mul_sum]
  rw [← Finset.mul_sum, e]
  have := mul_le_mul_of_nonneg_left (hB n) hc
  linarith

theorem subLin_const_mul {μ u : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hM : ∀ n, 0 ≤ M μ n)
    (hu : SubLin μ u) : SubLin μ (fun k => c * u k) := by
  intro γ hγ
  have hc1 : (0 : ℝ) < c + 1 := by linarith
  obtain ⟨B, hB⟩ := hu (γ / (c + 1)) (div_pos hγ hc1)
  refine ⟨c * B, fun n => ?_⟩
  rw [← Finset.mul_sum]
  have h1 := mul_le_mul_of_nonneg_left (hB n) hc
  have h2 : c * (γ / (c + 1)) ≤ γ := by
    rw [← mul_div_assoc, div_le_iff₀ hc1]
    nlinarith
  have h3 := mul_le_mul_of_nonneg_right h2 (hM n)
  nlinarith

theorem subLin_sum {A : Type*} [Fintype A] {μ u : A → ℕ → ℝ} (h : ∀ c, SubLin (μ c) (u c)) :
    SubLin (fun k => ∑ c, μ c k) (fun k => ∑ c, u c k) := by
  intro γ hγ
  choose B hB using fun c => h c γ hγ
  refine ⟨∑ c, B c, fun n => ?_⟩
  have e : M (fun k => ∑ c, μ c k) n = ∑ c, M (μ c) n := by
    unfold M
    exact Finset.sum_comm
  rw [Finset.sum_comm, e, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun c _ => hB c n

/-- **The assembled bound.**  If the stake's profit at her prices and the opposite stake's
profit at his are each at most a constant plus any positive multiple of a mass, and the leakage
of occasion `k` is at most `t k`, so is the disagreement less `2 t k`. -/
theorem assembled {μ a y Q X t : ℕ → ℝ}
    (hH : SubLin μ (fun k => a k * (y k - Q k)))
    (hA : SubLin μ (fun k => a k * (X k - y k)))
    (hL : ∀ k, leak (a k) (X k - Q k) ≤ t k) :
    SubLin μ (fun k => |a k| * |X k - Q k| - 2 * t k) := by
  refine (hH.add hA).mono fun k => ?_
  have := hL k
  rw [abs_mul_abs_eq]
  nlinarith

/-- **With nothing asked of her prices**: the disagreement, less the stake's profit at her
prices and `2 t k`, is at most a constant plus any positive multiple of the mass. -/
theorem assembled_recorded {μ a y Q X t : ℕ → ℝ}
    (hA : SubLin μ (fun k => a k * (X k - y k)))
    (hL : ∀ k, leak (a k) (X k - Q k) ≤ t k) :
    SubLin μ (fun k => |a k| * |X k - Q k| - a k * (y k - Q k) - 2 * t k) := by
  refine hA.mono fun k => ?_
  have := hL k
  rw [abs_mul_abs_eq]
  nlinarith

/-- **The transfer, in the `SubLin` form.**  A strategy of exposure at most `Mc` times the
witness's whose profit at his prices is `SubLin` has profit at her prices `SubLin`, less
`2 Mc t k`. -/
theorem transfer_subLin {μ a y Q X t s : ℕ → ℝ} {Mc : ℝ} (hMc : 0 ≤ Mc)
    (hM : ∀ n, 0 ≤ M μ n)
    (hD : SubLin μ (fun k => |a k| * |X k - Q k| - 2 * t k))
    (hs : ∀ k, |s k| ≤ Mc * |a k|)
    (hsX : SubLin μ (fun k => s k * (y k - X k))) :
    SubLin μ (fun k => s k * (y k - Q k) - 2 * Mc * t k) := by
  refine (hsX.add (subLin_const_mul hMc hM hD)).mono fun k => ?_
  have h1 : s k * (X k - Q k) ≤ |s k| * |X k - Q k| := by
    rw [← abs_mul]
    exact le_abs_self _
  have h2 := mul_le_mul_of_nonneg_right (hs k) (abs_nonneg (X k - Q k))
  nlinarith

/-! ## Her residual -/

section Her

variable (T Tb : TBet) (δ : ℚ)

/-- The weight of an upward move of her price, as a feature: `min 1 ((Q - p⁻)₊ / δ)`. -/
def Wp (k : ℕ) : EF :=
  eMin (EF.const 1) (EF.mul (EF.const δ⁻¹)
    (EF.max (EF.const 0) (eSub (eForecast T k) (eForecast Tb k))))

/-- The weight of a downward move of her price, as a feature: `min 1 ((p⁻ - Q)₊ / δ)`. -/
def Wm (k : ℕ) : EF :=
  eMin (EF.const 1) (EF.mul (EF.const δ⁻¹)
    (EF.max (EF.const 0) (eSub (eForecast Tb k) (eForecast T k))))

theorem rank_Wp (hd : ∀ k, Tb.d k ≤ T.d k) (k : ℕ) : (Wp T Tb δ k).rank ≤ T.d k :=
  rk_min (rk_const _ _) (rk_mul (rk_const _ _) (rk_max (rk_const _ _)
    (rk_sub (rank_eForecast T k) ((rank_eForecast Tb k).trans (hd k)))))

theorem rank_Wm (hd : ∀ k, Tb.d k ≤ T.d k) (k : ℕ) : (Wm T Tb δ k).rank ≤ T.d k :=
  rk_min (rk_const _ _) (rk_mul (rk_const _ _) (rk_max (rk_const _ _)
    (rk_sub ((rank_eForecast Tb k).trans (hd k)) (rank_eForecast T k))))

theorem den_Wp (P : History) (k : ℕ) :
    (Wp T Tb δ k).denote P = pw (δ : ℝ) (T.forecast P k - Tb.forecast P k) := by
  unfold Wp pw
  rw [d_min, d_mul, d_max, d_sub, den_eForecast, den_eForecast, d_const, d_const, d_const]
  push_cast
  rfl

theorem den_Wm (P : History) (k : ℕ) :
    (Wm T Tb δ k).denote P = pw (δ : ℝ) (-(T.forecast P k - Tb.forecast P k)) := by
  unfold Wm pw
  rw [d_min, d_mul, d_max, d_sub, den_eForecast, den_eForecast, d_const, d_const, d_const,
    neg_sub]
  push_cast
  rfl

theorem Wp_mem (hδ : 0 < δ) (P : History) (k : ℕ) :
    0 ≤ (Wp T Tb δ k).denote P ∧ (Wp T Tb δ k).denote P ≤ 1 := by
  rw [den_Wp]
  exact ⟨pw_nonneg (by exact_mod_cast hδ) _, pw_le_one _ _⟩

theorem Wm_mem (hδ : 0 < δ) (P : History) (k : ℕ) :
    0 ≤ (Wm T Tb δ k).denote P ∧ (Wm T Tb δ k).denote P ≤ 1 := by
  rw [den_Wm]
  exact ⟨pw_nonneg (by exact_mod_cast hδ) _, pw_le_one _ _⟩

/-- **Her exact stake**: her move `Q - p⁻` over `δ`, cut to `[-1, 1]`. -/
noncomputable def aex (P : History) (k : ℕ) : ℝ :=
  stake (δ : ℝ) (T.forecast P k - Tb.forecast P k)

theorem aex_eq (P : History) (k : ℕ) :
    aex T Tb δ P k = (Wp T Tb δ k).denote P - (Wm T Tb δ k).denote P := by
  rw [den_Wp, den_Wm]
  rfl

theorem abs_aex (hδ : 0 < δ) (P : History) (k : ℕ) :
    |aex T Tb δ P k| = (Wp T Tb δ k).denote P + (Wm T Tb δ k).denote P := by
  rw [den_Wp, den_Wm]
  exact stake_abs (by exact_mod_cast hδ) _

theorem abs_aex_le_one (hδ : 0 < δ) (P : History) (k : ℕ) : |aex T Tb δ P k| ≤ 1 :=
  abs_stake_le_one (by exact_mod_cast hδ) _

end Her

/-- One weight, one side: the weighted signed errors are `SubLin` against the weighted realised
mass. -/
theorem wside {T : TBet} {P : History} {DP : DeductiveProcess} {W : ℕ → EF} (h : T.Hyp P DP)
    (hW : ∀ k, (W k).rank ≤ T.d k) (hw : ∀ k, 0 ≤ (W k).denote P ∧ (W k).denote P ≤ 1)
    (up : Bool) (hne : WNoExploit T W hW P DP up) :
    SubLin (wmass T P W) (fun k => (W k).denote P * T.z P up k) :=
  SubLin.of_eps (fun n => M_nonneg (wmass_nonneg hw) n)
    (fun ε hε hε' => wsum_le h hW hw up hε hε' (fun j hj => hne j hj ε hε hε'))

/-- **Her residual.**  If no weighted account trader of her after-family, with the weight of an
upward move or of a downward one, on either side, exploits her market, the profit of her exact
stake at her after-prices is at most a constant plus any positive multiple of the stake's mass,
and so is its negative. -/
theorem her_resid {T Tb : TBet} {δ : ℚ} {P : History} {DP : DeductiveProcess}
    (h : T.Hyp P DP) (hd : ∀ k, Tb.d k ≤ T.d k) (hδ : 0 < δ)
    (hnp : ∀ up, WNoExploit T (Wp T Tb δ) (rank_Wp T Tb δ hd) P DP up)
    (hnm : ∀ up, WNoExploit T (Wm T Tb δ) (rank_Wm T Tb δ hd) P DP up) :
    SubLin (fun k => ι T.r k * |aex T Tb δ P k|)
        (fun k => ι T.r k * (aex T Tb δ P k * (T.Ym k - T.forecast P k))) ∧
      SubLin (fun k => ι T.r k * |aex T Tb δ P k|)
        (fun k => ι T.r k * (aex T Tb δ P k * (T.forecast P k - T.Ym k))) := by
  have hwp := Wp_mem T Tb δ hδ P
  have hwm := Wm_mem T Tb δ hδ P
  have mp : ∀ k, wmass T P (Wp T Tb δ) k ≤ ι T.r k * |aex T Tb δ P k| := fun k => by
    rw [abs_aex T Tb δ hδ]
    unfold wmass
    nlinarith [mul_nonneg (hwm k).1 (ι_nonneg T.r k)]
  have mm : ∀ k, wmass T P (Wm T Tb δ) k ≤ ι T.r k * |aex T Tb δ P k| := fun k => by
    rw [abs_aex T Tb δ hδ]
    unfold wmass
    nlinarith [mul_nonneg (hwp k).1 (ι_nonneg T.r k)]
  have s := fun (up : Bool) =>
    subLin_mass_mono mp (wside h (rank_Wp T Tb δ hd) hwp up (hnp up))
  have t := fun (up : Bool) =>
    subLin_mass_mono mm (wside h (rank_Wm T Tb δ hd) hwm up (hnm up))
  constructor
  · refine ((s true).add (t false)).mono fun k => le_of_eq ?_
    rw [aex_eq]
    simp only [TBet.z, sg, if_true, Bool.false_eq_true, if_false]
    ring
  · refine ((s false).add (t true)).mono fun k => le_of_eq ?_
    rw [aex_eq]
    simp only [TBet.z, sg, if_true, Bool.false_eq_true, if_false]
    ring

/-! ## His residual -/

/-- One cell, one side: the signed errors are `SubLin` against the count of the cell. -/
theorem cell_side {T : TBet} {P : History} {DP : DeductiveProcess} (h : T.Hyp P DP) (up : Bool)
    (hne : ∀ j, j < T.lag + 1 → ∀ ε : ℚ, 0 < ε → ε ≤ 1 / 6 →
      ¬ ((T.acct up j).trader ε).Exploits P DP) :
    SubLin (ι T.r) (fun k => T.z P up k) :=
  SubLin.of_eps (fun n => M_nonneg (ι_nonneg T.r) n)
    (fun ε hε hε' => h.sum_le up hε hε' (fun j hj => hne j hj ε hε hε'))

/-- One cell with a stake `x` of either sign, both directions. -/
theorem cell_pm {T : TBet} {P : History} {DP : DeductiveProcess} (h : T.Hyp P DP)
    (hne : ∀ (up : Bool) j, j < T.lag + 1 → ∀ ε : ℚ, 0 < ε → ε ≤ 1 / 6 →
      ¬ ((T.acct up j).trader ε).Exploits P DP) (x : ℝ) :
    SubLin (fun k => |x| * ι T.r k)
        (fun k => ι T.r k * (x * (T.Ym k - T.forecast P k))) ∧
      SubLin (fun k => |x| * ι T.r k)
        (fun k => ι T.r k * (x * (T.forecast P k - T.Ym k))) := by
  have hu := subLin_scale (abs_nonneg x) (cell_side h true (hne true))
  have hd := subLin_scale (abs_nonneg x) (cell_side h false (hne false))
  rcases le_total 0 x with hx | hx
  · constructor
    · refine hu.mono fun k => le_of_eq ?_
      simp only [TBet.z, sg, if_true]
      rw [abs_of_nonneg hx]
      ring
    · refine hd.mono fun k => le_of_eq ?_
      simp only [TBet.z, sg, Bool.false_eq_true, if_false]
      rw [abs_of_nonneg hx]
      ring
  · constructor
    · refine hd.mono fun k => le_of_eq ?_
      simp only [TBet.z, sg, Bool.false_eq_true, if_false]
      rw [abs_of_nonpos hx]
      ring
    · refine hu.mono fun k => le_of_eq ?_
      simp only [TBet.z, sg, if_true]
      rw [abs_of_nonpos hx]
      ring

/-- With the realised occasions of cell `c` being the sampled occasions whose cell is `c`, a
sum over cells against the cell indicators is the value at the occasion's cell. -/
theorem sum_cells {A : Type*} [Fintype A] [DecidableEq A] {s : ℕ → Bool} {cell : ℕ → A}
    {r : A → ℕ → Bool} (hr : ∀ c k, r c k = true ↔ (s k = true ∧ cell k = c)) (F : A → ℝ)
    (k : ℕ) : ∑ c, ι (r c) k * F c = ι s k * F (cell k) := by
  by_cases hs : s k = true
  · rw [Finset.sum_eq_single (cell k)]
    · rw [ι_of_true ((hr (cell k) k).2 ⟨hs, rfl⟩), ι_of_true hs]
    · intro c _ hc
      have : r c k = false := by
        cases hrc : r c k with
        | false => rfl
        | true => exact absurd ((hr c k).1 hrc).2.symm hc
      rw [ι_of_false this, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have hs' : s k = false := by simpa using hs
    rw [ι_of_false hs', zero_mul]
    refine Finset.sum_eq_zero fun c _ => ?_
    have : r c k = false := by
      cases hrc : r c k with
      | false => rfl
      | true => exact absurd ((hr c k).1 hrc).1 hs
    rw [ι_of_false this, zero_mul]

/-- **His residual.**  Cells `c : A`, each with its family of his market, realised exactly on
the sampled occasions whose cell is `c`, and a stake `st c` per cell.  If no account trader of
any cell exploits his market, the stake's profit at his prices over the sampled occasions is at
most a constant plus any positive multiple of the stake's mass, and so is its negative.  No
cell need occur infinitely often. -/
theorem his_resid {A : Type*} [Fintype A] [DecidableEq A] (Tm : A → TBet) {P : History}
    {DP : DeductiveProcess} {s : ℕ → Bool} {cell : ℕ → A}
    (hr : ∀ c k, (Tm c).r k = true ↔ (s k = true ∧ cell k = c))
    (hyp : ∀ c, (Tm c).Hyp P DP)
    (hne : ∀ c (up : Bool) j, j < (Tm c).lag + 1 → ∀ ε : ℚ, 0 < ε → ε ≤ 1 / 6 →
      ¬ (((Tm c).acct up j).trader ε).Exploits P DP)
    (st : A → ℝ) :
    SubLin (fun k => ι s k * |st (cell k)|)
        (fun k => ι s k *
          (st (cell k) * ((Tm (cell k)).Ym k - (Tm (cell k)).forecast P k))) ∧
      SubLin (fun k => ι s k * |st (cell k)|)
        (fun k => ι s k *
          (st (cell k) * ((Tm (cell k)).forecast P k - (Tm (cell k)).Ym k))) := by
  have hc := fun c => cell_pm (hyp c) (fun up j hj ε hε hε' => hne c up j hj ε hε hε') (st c)
  have hmass : ∀ k, ∑ c, |st c| * ι (Tm c).r k = ι s k * |st (cell k)| := fun k => by
    rw [← sum_cells hr (fun c => |st c|) k]
    exact Finset.sum_congr rfl fun c _ => by ring
  constructor
  · refine (subLin_mass_mono (fun k => le_of_eq ?_) (subLin_sum fun c => (hc c).1)).mono
      fun k => le_of_eq ?_
    · exact hmass k
    · show _ = ∑ c, ι (Tm c).r k * (st c * ((Tm c).Ym k - (Tm c).forecast P k))
      rw [sum_cells hr (fun c => st c * ((Tm c).Ym k - (Tm c).forecast P k)) k]
  · refine (subLin_mass_mono (fun k => le_of_eq ?_) (subLin_sum fun c => (hc c).2)).mono
      fun k => le_of_eq ?_
    · exact hmass k
    · show _ = ∑ c, ι (Tm c).r k * (st c * ((Tm c).forecast P k - (Tm c).Ym k))
      rw [sum_cells hr (fun c => st c * ((Tm c).forecast P k - (Tm c).Ym k)) k]

/-! ## The transfer bound -/

/-- **With nothing assumed of her.**  Sampled occasions `s`, cells with his families `Tm`, a
stake `st` per cell, any recorded after-price `Qh` and any settled quantity `y` that his
families read on the sampled occasions.  If no account trader of any cell exploits his market,
then: the recorded disagreement `|st| * |X - Qh|`, less the stake's recorded profit at her
readings `st * (y - Qh)` and twice the leakage, is at most a constant plus any positive
multiple of the stake's mass. -/
theorem one_price_any_principal {A : Type*} [Fintype A] [DecidableEq A] (Tm : A → TBet)
    {PA : History} {DPA : DeductiveProcess} {s : ℕ → Bool} {cell : ℕ → A}
    (hr : ∀ c k, (Tm c).r k = true ↔ (s k = true ∧ cell k = c))
    (hyp : ∀ c, (Tm c).Hyp PA DPA)
    (hne : ∀ c (up : Bool) j, j < (Tm c).lag + 1 → ∀ ε : ℚ, 0 < ε → ε ≤ 1 / 6 →
      ¬ (((Tm c).acct up j).trader ε).Exploits PA DPA)
    (st : A → ℝ) (Qh y : ℕ → ℝ) (hy : ∀ k, s k = true → (Tm (cell k)).Ym k = y k) :
    SubLin (fun k => ι s k * |st (cell k)|)
      (fun k => ι s k * (|st (cell k)| * |(Tm (cell k)).forecast PA k - Qh k|) -
        ι s k * (st (cell k) * (y k - Qh k)) -
        2 * (ι s k * leak (st (cell k)) ((Tm (cell k)).forecast PA k - Qh k))) := by
  refine (his_resid Tm hr hyp hne st).2.mono fun k => le_of_eq ?_
  rw [abs_mul_abs_eq]
  by_cases hs : s k = true
  · rw [ι_of_true hs, hy k hs]
    ring
  · have hs' : s k = false := by simpa using hs
    rw [ι_of_false hs']
    ring

/-- **The mismatch** between the record and her exact prices at an occasion: the recorded
stake against her exact stake, and the recorded after-price against her exact one. -/
noncomputable def mis (T Tb : TBet) (δ : ℚ) (P : History) (a Qh : ℕ → ℝ) (k : ℕ) : ℝ :=
  |a k - aex T Tb δ P k| + |Qh k - T.forecast P k|

/-- **The transfer bound for a principal whose market is not exploited by the witness
traders.**  Her market `P` with an after-family `T` and a before-family `Tb`; his market `PA`
with a family per cell; a stake per cell; a recorded after-price `Qh` in `[0, 1]`.  If no
weighted account trader of `T` with the weight of an upward or of a downward move exploits her
market, and no account trader of any cell exploits his, then: the recorded disagreement, less
twice the leakage and the mismatch, is at most a constant plus any positive multiple of the
mass of the recorded and the exact stake. -/
theorem one_price {A : Type*} [Fintype A] [DecidableEq A] {T Tb : TBet} {δ : ℚ} {P : History}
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
        ι s k * mis T Tb δ P (fun k => st (cell k)) Qh k) := by
  have hι : ∀ k, ι T.r k = ι s k := fun k => by
    unfold ι
    rw [hs k]
  have hA := subLin_mass_mono
    (ν := fun k => ι s k * (|st (cell k)| + |aex T Tb δ P k|)) (fun k => by
      nlinarith [mul_nonneg (ι_nonneg s k) (abs_nonneg (aex T Tb δ P k))])
    (one_price_any_principal Tm hr hyp hne st Qh T.Ym hy)
  have hH := subLin_mass_mono
    (ν := fun k => ι s k * (|st (cell k)| + |aex T Tb δ P k|)) (fun k => by
      rw [hι k]
      nlinarith [mul_nonneg (ι_nonneg s k) (abs_nonneg (st (cell k)))])
    (her_resid h hd hδ hnp hnm).1
  refine (hA.add hH).mono fun k => ?_
  rw [hι k]
  by_cases hsk : s k = true
  · rw [ι_of_true hsk]
    unfold mis
    have hY := T.Ym_mem k
    have hQ := hQh k
    have ha1 := abs_aex_le_one T Tb δ hδ P k
    have h1 : (st (cell k) - aex T Tb δ P k) * (T.Ym k - Qh k) ≤
        |st (cell k) - aex T Tb δ P k| := by
      have hb : |T.Ym k - Qh k| ≤ 1 := abs_le.2 ⟨by linarith [hY.1, hQ.2], by linarith [hY.2, hQ.1]⟩
      calc (st (cell k) - aex T Tb δ P k) * (T.Ym k - Qh k)
          ≤ |(st (cell k) - aex T Tb δ P k) * (T.Ym k - Qh k)| := le_abs_self _
        _ = |st (cell k) - aex T Tb δ P k| * |T.Ym k - Qh k| := abs_mul _ _
        _ ≤ |st (cell k) - aex T Tb δ P k| * 1 :=
            mul_le_mul_of_nonneg_left hb (abs_nonneg _)
        _ = _ := mul_one _
    have h2 : aex T Tb δ P k * (T.forecast P k - Qh k) ≤ |Qh k - T.forecast P k| := by
      calc aex T Tb δ P k * (T.forecast P k - Qh k)
          ≤ |aex T Tb δ P k * (T.forecast P k - Qh k)| := le_abs_self _
        _ = |aex T Tb δ P k| * |T.forecast P k - Qh k| := abs_mul _ _
        _ ≤ 1 * |T.forecast P k - Qh k| :=
            mul_le_mul_of_nonneg_right ha1 (abs_nonneg _)
        _ = |Qh k - T.forecast P k| := by rw [one_mul, abs_sub_comm]
    nlinarith
  · have hs' : s k = false := by simpa using hsk
    rw [ι_of_false hs']
    simp

/-! ## That the hypotheses on her market can be met -/

/-- The hypotheses of a family on the market and the process ask of the market only that the
prices used are nonnegative. -/
theorem hyp_of_market {T : TBet} {P P' : History} {DP : DeductiveProcess} (h : T.Hyp P DP)
    (hP' : ∀ day phi, 0 ≤ P' day phi) : T.Hyp P' DP where
  floor_summable := h.floor_summable
  price_nonneg := fun _ => ⟨hP' _ _, fun _ _ => hP' _ _⟩
  settled := h.settled
  consistent := h.consistent

/-- **A market that no witness trader exploits exists**, for every deductive process and every
pair of families: prices in `[0, 1]`, and no weighted account trader of the after-family with
the weight of an upward or of a downward move, on either side, exploits it. -/
theorem exists_her_market (DP : DeductiveProcess) (T Tb : TBet) (δ : ℚ)
    (hd : ∀ k, Tb.d k ≤ T.d k) :
    ∃ P : History, (∀ day phi, 0 ≤ P day phi ∧ P day phi ≤ 1) ∧
      (∀ up, WNoExploit T (Wp T Tb δ) (rank_Wp T Tb δ hd) P DP up) ∧
      (∀ up, WNoExploit T (Wm T Tb δ) (rank_Wm T Tb δ hd) P DP up) := by
  obtain ⟨f, hf⟩ := exists_surjective_nat (Bool × Bool × ℕ × ℚ)
  let g : Bool → Bool → ℕ → ℚ → Trader := fun b up j ε =>
    match b with
    | true => (wacct (T.acct up j) (Wp T Tb δ) (rank_Wp T Tb δ hd)).trader ε
    | false => (wacct (T.acct up j) (Wm T Tb δ) (rank_Wm T Tb δ hd)).trader ε
  obtain ⟨P, hP, hne⟩ := FirmOverTraders.exists_market DP
    (fun n => g (f n).1 (f n).2.1 (f n).2.2.1 (f n).2.2.2)
  refine ⟨P, hP, fun up j _ ε _ _ => ?_, fun up j _ ε _ _ => ?_⟩
  · obtain ⟨n, hn⟩ := hf (true, up, j, ε)
    have := hne n
    rw [hn] at this
    exact this
  · obtain ⟨n, hn⟩ := hf (false, up, j, ε)
    have := hne n
    rw [hn] at this
    exact this

/-- **Her side, inhabited on any record on which the family settles**: a market on which the
hypotheses of `her_resid` hold, and so its conclusion. -/
theorem exists_her_side {T Tb : TBet} {δ : ℚ} {P₀ : History} {DP : DeductiveProcess}
    (h₀ : T.Hyp P₀ DP) (hd : ∀ k, Tb.d k ≤ T.d k) (hδ : 0 < δ) :
    ∃ P : History, T.Hyp P DP ∧
      (∀ up, WNoExploit T (Wp T Tb δ) (rank_Wp T Tb δ hd) P DP up) ∧
      (∀ up, WNoExploit T (Wm T Tb δ) (rank_Wm T Tb δ hd) P DP up) ∧
      SubLin (fun k => ι T.r k * |aex T Tb δ P k|)
        (fun k => ι T.r k * (aex T Tb δ P k * (T.Ym k - T.forecast P k))) ∧
      SubLin (fun k => ι T.r k * |aex T Tb δ P k|)
        (fun k => ι T.r k * (aex T Tb δ P k * (T.forecast P k - T.Ym k))) := by
  obtain ⟨P, hP, hnp, hnm⟩ := exists_her_market DP T Tb δ hd
  have h := hyp_of_market h₀ (fun day phi => (hP day phi).1)
  exact ⟨P, h, hnp, hnm, her_resid h hd hδ hnp hnm⟩

/-! ## A witness

Her market and his are the market of `CalledOffLearner.Wit`, with its process.  Her
after-family is the score family of `WeightedBet.WWit`, whose forecast is `0` on day `0` and
`1/2` afterwards; her before-family is the family whose forecast is `0`.  So her price moves by
`1/2` at every occasion from `1` on.  At `δ = 1/2` her exact stake is `1` there and `0` at
occasion `0`.  One cell, with stake `1`; his family is her after-family. -/

namespace Wit1

/-- Her after-family. -/
def T : TBet := WWit.b true

/-- Her before-family. -/
def Tb : TBet := WWit.b false

theorem hd : ∀ k, Tb.d k ≤ T.d k := fun k => le_refl k

theorem hT : T.Hyp Wit.market Wit.process := WWit.hb true

theorem aex_one {k : ℕ} (hk : 1 ≤ k) : aex T Tb (1 / 2) Wit.market k = 1 := by
  unfold aex T Tb
  rw [WWit.fT hk, WWit.fF]
  exact stake_of_ge (by norm_num) (by norm_num)

theorem aex_zero : aex T Tb (1 / 2) Wit.market 0 = 0 := by
  unfold aex T Tb
  rw [WWit.fT0, WWit.fF, sub_zero]
  exact stake_zero _

/-- **The hypothesis package of `one_price` is inhabited**, and its conclusion on the
witness. -/
theorem holds :
    SubLin (fun k => ι Wit.sP k * (|(1 : ℝ)| + |aex T Tb (1 / 2) Wit.market k|))
      (fun k => ι Wit.sP k * (|(1 : ℝ)| * |T.forecast Wit.market k - T.forecast Wit.market k|) -
        2 * (ι Wit.sP k * leak 1 (T.forecast Wit.market k - T.forecast Wit.market k)) -
        ι Wit.sP k * mis T Tb (1 / 2) Wit.market (fun _ => 1)
          (fun k => T.forecast Wit.market k) k) :=
  one_price (A := Unit) (T := T) (Tb := Tb) (δ := 1 / 2) (P := Wit.market)
    (DP := Wit.process) (fun _ => T) (PA := Wit.market) (DPA := Wit.process)
    (s := Wit.sP) (cell := fun _ => ())
    hT hd (by norm_num)
    (fun up => WWit.ne_w true _ _ (Wp_mem T Tb (1 / 2) (by norm_num) Wit.market) up)
    (fun up => WWit.ne_w true _ _ (Wm_mem T Tb (1 / 2) (by norm_num) Wit.market) up)
    (fun _ => rfl)
    (fun _ _ => ⟨fun h => ⟨h, Subsingleton.elim _ _⟩, fun h => h.1⟩)
    (fun _ => hT)
    (fun _ up j hj ε hε hε' => Wit.okS.not_exploits up j hj ε hε hε')
    (fun _ => 1) (fun k => T.forecast Wit.market k) (fun k => hT.forecast_mem k)
    (fun _ _ => rfl)

end Wit1

end Workspace.Deference.Contrib.OnePriceAcrossBooks

#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.leak
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.leak_nonneg
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.leak_neg
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.abs_mul_abs_eq
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.core_identity
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.transfer_le
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.pw
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.stake
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.pw_nonneg
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.pw_le_one
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.pw_of_nonpos
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.pw_le
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.stake_abs
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.abs_stake_le_one
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.leak_scale
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.leak_stake_le
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.stake_of_ge
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.stake_zero
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.subLin_mass_mono
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.subLin_scale
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.subLin_const_mul
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.subLin_sum
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.assembled
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.assembled_recorded
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.transfer_subLin
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.Wp
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.Wm
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.rank_Wp
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.rank_Wm
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.den_Wp
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.den_Wm
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.Wp_mem
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.Wm_mem
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.aex
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.aex_eq
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.abs_aex
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.abs_aex_le_one
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.wside
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.her_resid
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.cell_side
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.cell_pm
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.sum_cells
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.his_resid
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.one_price_any_principal
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.mis
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.one_price
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.hyp_of_market
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.exists_her_market
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.exists_her_side
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.Wit1.T
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.Wit1.Tb
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.Wit1.hd
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.Wit1.hT
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.Wit1.aex_one
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.Wit1.aex_zero
#print axioms Workspace.Deference.Contrib.OnePriceAcrossBooks.Wit1.holds
