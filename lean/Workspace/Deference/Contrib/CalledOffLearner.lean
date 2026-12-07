/-
# The called-off bet, extended: quantities in `[0, 1]`, delayed settlement, a menu, and T1

Round `prompts/2026-12-05-two-inductor-representation/`, second follow-up
(`PROMPT-followup-2.md` §2 B).  `CalledOffBet.lean` beside this file has the lemma in its
smallest form: one condition family, a binary target, settled before the next forecast day.
The representation is
`projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REPRESENTATION.md`;
this file is steps 1 and 2 of its §6 and the Lean witness of step 3.

**A settlement account** (`Acct`, `Acct.Hyp`, `Acct.Hyp.sum_le`).  Forecast days and, for each
episode, a list of unit trades with the truth value each traded sentence turns out to have; an
episode with the empty list is one in which the account does not bet.  Its trader
(`Acct.trader`) stakes `ε` times its settled wealth on the unit trades.  The hypothesis asks
that when the account bets, every earlier episode of the account is settled.  If the trader
does not exploit the market, `ε` times the sum of the signed errors is at most a constant plus
`4 ε²` times the number of realised occasions.

**A quantity in `[0, 1]`** (`TBet`, `TBet.units`, `TBet.forecast`).  One aggregate threshold
portfolio per episode: for each of `mesh k` thresholds the called-off trade of
`CalledOffBet.lean`, scaled by `1 / mesh k`; the forecast is the average over thresholds of the
floored, capped conditional prices.  `TBet.Reads.Ym_sub`: the threshold average is within
`1 / mesh k` of the quantity.

**Delay** (`TBet.acct`, `TBet.Hyp.acctHyp`, `TBet.Hyp.sum_le`).  Every sentence of episode `k`
is settled by stage `d (k + lag + 1)`.  Account `j < lag + 1` bets at the episodes congruent to
`j` modulo `lag + 1`; each is a settlement account, and their bounds add up.

**A menu** (`menu_bias_le`, `menu_unbiased`).  Finitely many slots, the condition of slot `c`
realised exactly on the sampled occasions at which the choice is `c`.  If no account trader of
any slot exploits the market and the sampled occasions are infinitely many, the average over
them of `Y k − forecast k` of the chosen slot has `limsup ≤ 0`, and so has the average of
`forecast k − Y k`; the mesh error tends to zero.  No slot need be chosen infinitely often.

**T1** (`Learner`, `Learner.toWindow`, `Learner.l1`, `l2`, `l3`, `Learner.T1`).  A structure
carrying the record sequences, a market, a deductive process and three families of bets, each
conditioned on the event it is tested on, with the no-exploitation hypothesis for the test
traders; a map to `DesignExploration.Window`; (L1), (L2), (L3) with allowances `0` in the forms
`Explore.conclusion2`, `conclusion3` and `Window.conclusion4` take; and the three inequalities.
(L2) uses the field `sA_ne`: at a sampled A-start his proposal is not the reference slot.
(B1) at sampled A-starts, (B2), (B4) and the divergence of the three counts are hypotheses of
`Learner.T1`.

**A witness with learning** (`Wit`).  `Wit.learner` inhabits `Learner`; `Wit.b1`, `Wit.b2`,
`Wit.balance`, `Wit.divP`, `Wit.divA`, `Wit.divR` inhabit the hypotheses of `Learner.T1`;
`Wit.T1` is the conclusion on it.  The market prices each kind of sampled start at `1/2`, and
`Wit.early_wrong`: its forecast of the score of episode `0` is `0` against a realised `1/2`.
`TBet.Hyp.not_exploits_of_flat` is what makes the test traders harmless there: realised gains
vanish from episode `1` on.

Not here: that any test trader is efficiently computable; existence of a market for a record
that is not computable, or for any record but the witness's (the representation's E1′); (B4)
from a coin; a rate.

Names are provisional (`AGENTS.md` standard 6).
-/
import Workspace.Deference.Contrib.CalledOffBet

namespace Workspace.Deference.Contrib.CalledOffLearner

open LogicalInduction
open Workspace.Deference.Contrib.DeconfusingCorrigibility (LimsupLE)
open Workspace.Deference.Contrib.DesignTheorem (M avg limsupLE_const_mul)
open Workspace.Deference.Contrib.DesignExploration
open Workspace.Deference.Contrib.CalledOffBet

/-! ## Arithmetic -/

theorem qi_nonneg (b : Bool) : (0 : ℝ) ≤ ((qi b : ℚ) : ℝ) := by cases b <;> simp [qi]

theorem qi_le_one (b : Bool) : ((qi b : ℚ) : ℝ) ≤ 1 := by cases b <;> simp [qi]

theorem qi_and (x y : Bool) : ((qi (x && y) : ℚ) : ℝ) = ((qi y : ℚ) : ℝ) * ((qi x : ℚ) : ℝ) := by
  cases x <;> cases y <;> simp [qi]

/-- The unit gain of a called-off trade is at least `−3` at nonnegative prices and payouts in
`[0, 1]`. -/
theorem gain_ge_neg_three (up : Bool) {a b η w₂ wφ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hη : 0 < η)
    (hη1 : η ≤ 1) (h2 : 0 ≤ w₂) (h2' : w₂ ≤ 1) (hφ : 0 ≤ wφ) (hφ' : wφ ≤ 1) :
    -3 ≤ gain up a b η (w₂ * wφ) w₂ := by
  have hg := gain_ge up (wφ := wφ) ha hb hη h2 hφ'
  have hc0 := fc_nonneg (b := b) ha hη
  have hc1 := fc_le_one a b η
  have hprod : -1 ≤ sg up * (w₂ * (wφ - fc a b η)) := by
    cases up
    · simp only [sg, Bool.false_eq_true, if_false]
      nlinarith [mul_nonneg h2 hφ, mul_nonneg h2 (sub_nonneg.2 hc1),
        mul_nonneg (sub_nonneg.2 h2') hφ, mul_nonneg h2 hc0]
    · simp only [sg, if_true]
      nlinarith [mul_nonneg h2 hφ, mul_nonneg h2 (sub_nonneg.2 hc1),
        mul_nonneg (sub_nonneg.2 h2') hc0, mul_nonneg h2 hc0]
  linarith

/-- The last index below `N` with a property. -/
theorem exists_last (p : ℕ → Prop) :
    ∀ N : ℕ, (∃ k, k < N ∧ p k) → ∃ m, m < N ∧ p m ∧ ∀ k, m < k → k < N → ¬ p k
  | 0, ⟨k, hk, _⟩ => absurd hk (Nat.not_lt_zero k)
  | N + 1, ⟨k, hk, hpk⟩ => by
      classical
      by_cases hN : p N
      · exact ⟨N, Nat.lt_succ_self N, hN, fun j h1 h2 => by omega⟩
      · have hk' : k < N := by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
          · exact h
          · subst h
            exact absurd hpk hN
        obtain ⟨m, hm, hpm, hmax⟩ := exists_last p N ⟨k, hk', hpk⟩
        refine ⟨m, Nat.lt_succ_of_lt hm, hpm, fun j h1 h2 => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h
        · exact hmax j h1 h
        · subst h
          exact hN

/-- Two episodes of one settlement account are at least `L + 1` apart. -/
theorem spaced {L j k k' : ℕ} (hk : k % (L + 1) = j) (hk' : k' % (L + 1) = j) (h : k < k') :
    k + L + 1 ≤ k' := by
  have h0 : (k' - k) % (L + 1) = 0 := Nat.sub_mod_eq_zero_of_mod_eq (hk'.trans hk.symm)
  have hpos : 0 < k' - k := Nat.sub_pos_of_lt h
  have hle : L + 1 ≤ k' - k := Nat.le_of_dvd hpos (Nat.dvd_of_mod_eq_zero h0)
  omega

theorem sum_affine (c₁ c₂ : ℝ) (f : ℕ → ℝ) (m : ℕ) :
    ∑ t ∈ Finset.range m, (c₁ * f t - c₂) = c₁ * ∑ t ∈ Finset.range m, f t - m * c₂ := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      push_cast
      ring

theorem sum_range_ge (lo : ℝ) (f : ℕ → ℝ) (m : ℕ) (h : ∀ t, t < m → lo ≤ f t) :
    m * lo ≤ ∑ t ∈ Finset.range m, f t := by
  have := Finset.sum_le_sum (s := Finset.range m) (f := fun _ => lo) (g := f)
    (fun t ht => h t (Finset.mem_range.1 ht))
  simpa using this

theorem sum_range_le (hi : ℝ) (f : ℕ → ℝ) (m : ℕ) (h : ∀ t, t < m → f t ≤ hi) :
    ∑ t ∈ Finset.range m, f t ≤ m * hi := by
  have := Finset.sum_le_sum (s := Finset.range m) (f := f) (g := fun _ => hi)
    (fun t ht => h t (Finset.mem_range.1 ht))
  simpa using this

theorem avg_ge {lo : ℝ} {f : ℕ → ℝ} {m : ℕ} (hm : 0 < m) (h : ∀ t, t < m → lo ≤ f t) :
    lo ≤ 1 / (m : ℝ) * ∑ t ∈ Finset.range m, f t := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 := sum_range_ge lo f m h
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hm']
  linarith

theorem avg_le {hi : ℝ} {f : ℕ → ℝ} {m : ℕ} (hm : 0 < m) (h : ∀ t, t < m → f t ≤ hi) :
    1 / (m : ℝ) * ∑ t ∈ Finset.range m, f t ≤ hi := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 := sum_range_le hi f m h
  rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hm']
  linarith

/-- Counting thresholds below `u`: with `f t = 1` when `t < u` and `0` otherwise, the count of
the first `m` thresholds lies in `[u, u + 1]` when `0 ≤ u ≤ m`. -/
theorem thr_count {u : ℝ} (hu : 0 ≤ u) {f : ℕ → ℝ} {m : ℕ}
    (hf : ∀ t, t < m → f t = if (t : ℝ) < u then 1 else 0) :
    ∀ T, T ≤ m →
      (((T : ℝ) ≤ u → ∑ t ∈ Finset.range T, f t = T) ∧
        (u ≤ (T : ℝ) → u ≤ ∑ t ∈ Finset.range T, f t) ∧
        ∑ t ∈ Finset.range T, f t ≤ T ∧ ∑ t ∈ Finset.range T, f t ≤ u + 1) := by
  intro T
  induction T with
  | zero =>
      intro _
      refine ⟨fun _ => by simp, fun h => by simpa using h, by simp, by simp; linarith⟩
  | succ T ih =>
      intro hT
      obtain ⟨i1, i2, i3, i4⟩ := ih (Nat.le_of_succ_le hT)
      rw [Finset.sum_range_succ, hf T (Nat.lt_of_succ_le hT)]
      push_cast
      by_cases hlt : (T : ℝ) < u
      · rw [if_pos hlt]
        have e := i1 hlt.le
        refine ⟨fun _ => by linarith, fun _ => by linarith, by linarith, by linarith⟩
      · rw [if_neg hlt]
        push Not at hlt
        refine ⟨fun h => by linarith, fun _ => by linarith [i2 hlt], by linarith, by linarith⟩

/-! ## Lists of unit trades with their realised payouts -/

/-- The value of a list of entries `(coefficient, sentence, realised truth value)` at day-`m`
prices, in a world paying `w`. -/
noncomputable def lval (P : History) (m : ℕ) (w : Sentence → ℝ)
    (l : List (EF × Sentence × Bool)) : ℝ :=
  (l.map (fun p => p.1.denote P * (w p.2.1 - P m p.2.1))).sum

/-- The realised value: each sentence pays its recorded truth value. -/
noncomputable def rval (P : History) (m : ℕ) (l : List (EF × Sentence × Bool)) : ℝ :=
  (l.map (fun p => p.1.denote P * (((qi p.2.2 : ℚ) : ℝ) - P m p.2.1))).sum

/-- The realised value as a feature of day-`m` prices. -/
def eVal (m : ℕ) : List (EF × Sentence × Bool) → EF
  | [] => EF.const 0
  | p :: l => EF.add (EF.mul p.1 (eSub (EF.const (qi p.2.2)) (EF.price p.2.1 m))) (eVal m l)

theorem lval_nil (P : History) (m : ℕ) (w : Sentence → ℝ) : lval P m w [] = 0 := by simp [lval]

theorem rval_nil (P : History) (m : ℕ) : rval P m [] = 0 := by simp [rval]

theorem lval_cons (P : History) (m : ℕ) (w : Sentence → ℝ) (p : EF × Sentence × Bool)
    (l : List (EF × Sentence × Bool)) :
    lval P m w (p :: l) = p.1.denote P * (w p.2.1 - P m p.2.1) + lval P m w l := by
  simp [lval]

theorem rval_cons (P : History) (m : ℕ) (p : EF × Sentence × Bool)
    (l : List (EF × Sentence × Bool)) :
    rval P m (p :: l) = p.1.denote P * (((qi p.2.2 : ℚ) : ℝ) - P m p.2.1) + rval P m l := by
  simp [rval]

theorem lval_append (P : History) (m : ℕ) (w : Sentence → ℝ)
    (l₁ l₂ : List (EF × Sentence × Bool)) :
    lval P m w (l₁ ++ l₂) = lval P m w l₁ + lval P m w l₂ := by
  simp [lval]

theorem rval_append (P : History) (m : ℕ) (l₁ l₂ : List (EF × Sentence × Bool)) :
    rval P m (l₁ ++ l₂) = rval P m l₁ + rval P m l₂ := by
  simp [rval]

theorem den_eVal (P : History) (m : ℕ) (l : List (EF × Sentence × Bool)) :
    (eVal m l).denote P = rval P m l := by
  induction l with
  | nil => simp [eVal, rval, d_const]
  | cons p l ih =>
      rw [rval_cons, ← ih]
      simp only [eVal, d_add, d_mul, d_sub, d_const, d_price]

theorem rank_eVal {m n : ℕ} (hmn : m ≤ n) :
    ∀ l : List (EF × Sentence × Bool), (∀ p ∈ l, p.1.rank ≤ n) → (eVal m l).rank ≤ n
  | [], _ => rk_const _ _
  | p :: l, h =>
      rk_add (rk_mul (h p (by simp)) (rk_sub (rk_const _ _) (rk_price _ hmn)))
        (rank_eVal hmn l (fun q hq => h q (by simp [hq])))

/-- If the world pays every sentence of the list its recorded truth value, the value is the
realised value. -/
theorem lval_eq_rval {P : History} {m : ℕ} {w : Sentence → ℝ} {l : List (EF × Sentence × Bool)}
    (h : ∀ p ∈ l, w p.2.1 = ((qi p.2.2 : ℚ) : ℝ)) : lval P m w l = rval P m l := by
  induction l with
  | nil => simp [lval, rval]
  | cons p l ih =>
      rw [lval_cons, rval_cons, h p (by simp), ih (fun q hq => h q (by simp [hq]))]

/-- The trades of a list scaled by a coefficient. -/
def scaled (c : EF) (l : List (EF × Sentence × Bool)) : List (EF × Sentence) :=
  l.map (fun p => (EF.mul c p.1, p.2.1))

theorem scaled_value (P : History) (m : ℕ) (w : Sentence → ℝ) (c : EF)
    (l : List (EF × Sentence × Bool)) :
    ((scaled c l).map (fun p => p.1.denote P * (w p.2 - P m p.2))).sum =
      c.denote P * lval P m w l := by
  induction l with
  | nil => simp [scaled, lval]
  | cons p l ih =>
      have e1 : scaled c (p :: l) = (EF.mul c p.1, p.2.1) :: scaled c l := rfl
      rw [e1, lval_cons, List.map_cons, List.sum_cons, ih]
      simp only [d_mul]
      ring

/-! ## A settlement account -/

/-- **A settlement account**: forecast days and, for each episode, a list of unit trades with
the truth value each traded sentence turns out to have.  An episode with the empty list is one
in which the account does not bet. -/
structure Acct where
  /-- The forecast day of episode `k`. -/
  d : ℕ → ℕ
  d_strictMono : StrictMono d
  /-- The unit trades of episode `k`. -/
  unit : ℕ → List (EF × Sentence × Bool)
  rank_unit : ∀ k, ∀ p ∈ unit k, p.1.rank ≤ d k

namespace Acct

variable (Q : Acct)

theorem le_d (k : ℕ) : k ≤ Q.d k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (Q.d_strictMono (Nat.lt_succ_self k)))

/-- Settled wealth before episode `k`, as a feature of earlier prices. -/
def eWealth (ε : ℚ) : ℕ → EF
  | 0 => EF.const 1
  | k + 1 => EF.mul (eWealth ε k)
      (EF.add (EF.const 1) (EF.mul (EF.const ε) (eVal (Q.d k) (Q.unit k))))

theorem rank_eWealth (ε : ℚ) (k : ℕ) : (Q.eWealth ε k).rank ≤ Q.d k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      have hk : Q.d k ≤ Q.d (k + 1) := (Q.d_strictMono (Nat.lt_succ_self k)).le
      exact rk_mul (ih.trans hk)
        (rk_add (rk_const _ _) (rk_mul (rk_const _ _)
          (rank_eVal hk (Q.unit k) (fun p hp => (Q.rank_unit k p hp).trans hk))))

/-- The trades of episode `k`: the unit trades scaled by the stake. -/
def trades (ε : ℚ) (k : ℕ) : List (EF × Sentence) :=
  scaled (EF.mul (EF.const ε) (Q.eWealth ε k)) (Q.unit k)

theorem rank_trades (ε : ℚ) (k : ℕ) : ∀ p ∈ Q.trades ε k, p.1.rank ≤ Q.d k := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  exact rk_mul (rk_mul (rk_const _ _) (Q.rank_eWealth ε k)) (Q.rank_unit k q hq)

open Classical in
/-- **The account's trader** at stake fraction `ε`: on forecast day `d k` the unit trades of
episode `k` scaled by `ε` times its settled wealth, on other days nothing. -/
noncomputable def trader (ε : ℚ) : Trader where
  strat n :=
    if h : ∃ k, Q.d k = n then
      ⟨Q.trades ε h.choose,
        fun p hp => (Q.rank_trades ε h.choose p hp).trans (le_of_eq h.choose_spec)⟩
    else ⟨[], by simp⟩

theorem strat_at (ε : ℚ) (k : ℕ) : ((Q.trader ε).strat (Q.d k)).trades = Q.trades ε k := by
  have h : ∃ j, Q.d j = Q.d k := ⟨k, rfl⟩
  have hk : h.choose = k := Q.d_strictMono.injective h.choose_spec
  simp only [trader, dif_pos h]
  rw [hk]

theorem strat_off (ε : ℚ) {n : ℕ} (h : ¬ ∃ k, Q.d k = n) :
    ((Q.trader ε).strat n).trades = [] := by
  simp only [trader, dif_neg h]

variable (P : History)

/-- The unit gain of episode `k` in a world paying `w`. -/
noncomputable def G (k : ℕ) (w : Sentence → ℝ) : ℝ := lval P (Q.d k) w (Q.unit k)

/-- The realised unit gain of episode `k`. -/
noncomputable def rgain (k : ℕ) : ℝ := rval P (Q.d k) (Q.unit k)

/-- Settled wealth before episode `k`. -/
noncomputable def wealth (ε : ℚ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => wealth ε k * (1 + (ε : ℝ) * Q.rgain P k)

theorem G_nil {k : ℕ} (h : Q.unit k = []) (w : Sentence → ℝ) : Q.G P k w = 0 := by
  unfold G
  rw [h, lval_nil]

theorem rgain_nil {k : ℕ} (h : Q.unit k = []) : Q.rgain P k = 0 := by
  unfold rgain
  rw [h, rval_nil]

theorem den_eWealth (ε : ℚ) (k : ℕ) : (Q.eWealth ε k).denote P = Q.wealth P ε k := by
  induction k with
  | zero => simp [eWealth, wealth, d_const]
  | succ k ih =>
      simp only [eWealth, wealth, d_mul, d_add, d_const, den_eVal, ih, Rat.cast_one, rgain]

theorem value_at (ε : ℚ) (w : Sentence → ℝ) (k : ℕ) :
    ((Q.trader ε).strat (Q.d k)).value P w = (ε : ℝ) * Q.wealth P ε k * Q.G P k w := by
  unfold Strategy.value
  rw [Q.strat_at ε k]
  unfold trades
  rw [scaled_value]
  simp only [d_mul, d_const, den_eWealth, G]

theorem value_off (ε : ℚ) (w : Sentence → ℝ) {n : ℕ} (h : ¬ ∃ k, Q.d k = n) :
    ((Q.trader ε).strat n).value P w = 0 := by
  unfold Strategy.value
  rw [Q.strat_off ε h]
  simp

/-- The number of episodes whose forecast day is at most `n`. -/
noncomputable def epi (n : ℕ) : ℕ := sInf {k | n < Q.d k}

theorem epi_spec (n : ℕ) : n < Q.d (Q.epi n) :=
  Nat.sInf_mem (s := {k | n < Q.d k}) ⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self n) (Q.le_d _)⟩

theorem lt_epi_iff (n k : ℕ) : k < Q.epi n ↔ Q.d k ≤ n := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have : Q.epi n ≤ k := Nat.sInf_le (s := {k | n < Q.d k}) hc
    omega
  · intro h
    by_contra hc
    push Not at hc
    have h1 := Q.d_strictMono.monotone hc
    have h2 := Q.epi_spec n
    omega

theorem epi_at (m : ℕ) : Q.epi (Q.d m) = m + 1 :=
  le_antisymm
    (Nat.sInf_le (s := {k | Q.d m < Q.d k}) (Q.d_strictMono (Nat.lt_succ_self m)))
    (Nat.succ_le_of_lt ((Q.lt_epi_iff (Q.d m) m).2 le_rfl))

/-- **Net worth** on day `n` in world `v`: the sum over the episodes forecast by day `n` of
stake times unit gain. -/
theorem netWorth_eq (ε : ℚ) (v : PCWorld) (n : ℕ) :
    (Q.trader ε).netWorth P v n =
      ∑ k ∈ Finset.range (Q.epi n), (ε : ℝ) * Q.wealth P ε k * Q.G P k v.payout := by
  unfold Trader.netWorth
  have hset : (Finset.range (n + 1)).filter (fun k => Q.d k ≤ n) = Finset.range (Q.epi n) := by
    ext k
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range, Q.lt_epi_iff]
    exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_le ((Q.le_d k).trans h), h⟩⟩
  rw [← hset]
  have hsub : ((Finset.range (n + 1)).filter (fun k => Q.d k ≤ n)).image Q.d ⊆
      Finset.range (n + 1) := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hi
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hk).2)
  have hzero : ∀ i ∈ Finset.range (n + 1),
      i ∉ ((Finset.range (n + 1)).filter (fun k => Q.d k ≤ n)).image Q.d →
      ((Q.trader ε).strat i).value P v.payout = 0 := by
    intro i hi hni
    apply Q.value_off P ε
    rintro ⟨k, rfl⟩
    have hk : Q.d k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
    exact hni (Finset.mem_image.2 ⟨k, Finset.mem_filter.2
      ⟨Finset.mem_range.2 (Nat.lt_succ_of_le ((Q.le_d k).trans hk)), hk⟩, rfl⟩)
  rw [← Finset.sum_subset hsub hzero,
    Finset.sum_image (fun x _ y _ h => Q.d_strictMono.injective h)]
  exact Finset.sum_congr rfl fun k _ => Q.value_at P ε v.payout k

theorem wealth_sum (ε : ℚ) (m : ℕ) :
    ∑ k ∈ Finset.range m, (ε : ℝ) * Q.wealth P ε k * Q.rgain P k = Q.wealth P ε m - 1 := by
  induction m with
  | zero => simp [wealth]
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [wealth]
      ring

/-- Settled wealth does not change over episodes in which the account does not bet. -/
theorem wealth_const (ε : ℚ) {m k : ℕ} (hmk : m ≤ k)
    (h0 : ∀ k', m ≤ k' → k' < k → Q.unit k' = []) : Q.wealth P ε k = Q.wealth P ε m := by
  induction k, hmk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
      have h1 := ih (fun k' h1 h2 => h0 k' h1 (Nat.lt_succ_of_lt h2))
      have h2 : Q.rgain P k = 0 := Q.rgain_nil P (h0 k hk (Nat.lt_succ_self k))
      simp only [wealth, h1, h2]
      ring

/-- **The hypotheses on an account**, against a market and a deductive process: a floor `η`,
a signed error `z` supported on the realised occasions `r`. -/
structure Hyp (DP : DeductiveProcess) (η z : ℕ → ℝ) (r : ℕ → Bool) : Prop where
  floor_summable : ∃ H : ℝ, ∀ n, ∑ k ∈ Finset.range n, η k ≤ H
  η_nonneg : ∀ k, 0 ≤ η k
  η_le_one : ∀ k, η k ≤ 1
  z_sq : ∀ k, z k ^ 2 ≤ ι r k
  /-- The realised unit gain is at least the signed error less twice the floor. -/
  rgain_ge : ∀ k, z k - 2 * η k ≤ Q.rgain P k
  /-- The unit gain in any world is at least `−3`. -/
  world_ge : ∀ k (v : PCWorld), -3 ≤ Q.G P k v.payout
  /-- **Settlement before the account bets again**: when the account bets at `k'`, every world
  consistent with stage `d k'` gives the sentences of each earlier episode their recorded
  values. -/
  settled : ∀ k k', k < k' → Q.unit k' ≠ [] → ∀ v : PCWorld,
    v.ConsistentWith (DP.D (Q.d k')) → ∀ p ∈ Q.unit k, v.payout p.2.1 = ((qi p.2.2 : ℚ) : ℝ)
  consistent : ∀ n, ∃ v : PCWorld, v.ConsistentWith (DP.D n)
  /-- The account bets infinitely often. -/
  active : ∀ m, ∃ k, m ≤ k ∧ Q.unit k ≠ []

variable {Q P} {DP : DeductiveProcess} {η z : ℕ → ℝ} {r : ℕ → Bool}

theorem Hyp.z_ge (h : Q.Hyp P DP η z r) (k : ℕ) : -1 ≤ z k := by
  have h1 := h.z_sq k
  have h2 := Bet.ι_le_one r k
  nlinarith [sq_nonneg (z k + 1)]

theorem Hyp.rgain_ge_neg_three (h : Q.Hyp P DP η z r) (k : ℕ) : -3 ≤ Q.rgain P k := by
  have h1 := h.rgain_ge k
  have h2 := h.z_ge k
  have h3 := h.η_le_one k
  linarith

theorem Hyp.wealth_pos (h : Q.Hyp P DP η z r) {ε : ℚ} (hε : 0 < ε) (hε' : ε ≤ 1 / 6) (k : ℕ) :
    0 < Q.wealth P ε k := by
  induction k with
  | zero => simp [wealth]
  | succ k ih =>
      have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
      have hεr' : (ε : ℝ) ≤ 1 / 6 := cast_le_sixth hε'
      have h1 := h.rgain_ge_neg_three k
      have h2 : 0 < 1 + (ε : ℝ) * Q.rgain P k := by nlinarith
      simp only [wealth]
      exact mul_pos ih h2

/-- **Net worth in a consistent world.**  Either the account has not bet by day `n`, or with
`m` the last episode by day `n` in which it bet, net worth is the wealth settled before `m`
less one, plus the stake of `m` times its unit gain in that world. -/
theorem Hyp.nw_decomp (h : Q.Hyp P DP η z r) (ε : ℚ) {v : PCWorld} {n : ℕ}
    (hv : v.ConsistentWith (DP.D n)) :
    ((∀ k, k < Q.epi n → Q.unit k = []) ∧ (Q.trader ε).netWorth P v n = 0) ∨
      ∃ m, m < Q.epi n ∧ Q.unit m ≠ [] ∧ (∀ k, m < k → k < Q.epi n → Q.unit k = []) ∧
        (Q.trader ε).netWorth P v n =
          (Q.wealth P ε m - 1) + (ε : ℝ) * Q.wealth P ε m * Q.G P m v.payout := by
  rw [Q.netWorth_eq P ε v n]
  by_cases hex : ∃ k, k < Q.epi n ∧ Q.unit k ≠ []
  · right
    obtain ⟨m, hm1, hm2, hmax⟩ := exists_last (fun k => Q.unit k ≠ []) (Q.epi n) hex
    have hmax' : ∀ k, m < k → k < Q.epi n → Q.unit k = [] :=
      fun k h1 h2 => not_not.1 (hmax k h1 h2)
    refine ⟨m, hm1, hm2, hmax', ?_⟩
    have hdm : Q.d m ≤ n := (Q.lt_epi_iff n m).1 hm1
    have hvm : v.ConsistentWith (DP.D (Q.d m)) := fun χ hχ => hv χ (DP.mono_le hdm hχ)
    have hterm : ∀ k ∈ Finset.range (Q.epi n), k ≠ m →
        (ε : ℝ) * Q.wealth P ε k * Q.G P k v.payout =
          (ε : ℝ) * Q.wealth P ε k * Q.rgain P k := by
      intro k hk hkm
      rcases lt_or_gt_of_ne hkm with h1 | h1
      · have : Q.G P k v.payout = Q.rgain P k := lval_eq_rval (h.settled k m h1 hm2 v hvm)
        rw [this]
      · have hnil := hmax' k h1 (Finset.mem_range.1 hk)
        rw [Q.G_nil P hnil, Q.rgain_nil P hnil]
    have hdiff : ∑ k ∈ Finset.range (Q.epi n),
        ((ε : ℝ) * Q.wealth P ε k * Q.G P k v.payout -
          (ε : ℝ) * Q.wealth P ε k * Q.rgain P k) =
        (ε : ℝ) * Q.wealth P ε m * Q.G P m v.payout -
          (ε : ℝ) * Q.wealth P ε m * Q.rgain P m := by
      apply Finset.sum_eq_single_of_mem m (Finset.mem_range.2 hm1)
      intro k hk hkm
      rw [hterm k hk hkm, sub_self]
    rw [Finset.sum_sub_distrib, Q.wealth_sum P ε] at hdiff
    have hW : Q.wealth P ε (Q.epi n) = Q.wealth P ε (m + 1) :=
      Q.wealth_const P ε (Nat.succ_le_of_lt hm1)
        (fun k h1 h2 => hmax' k (Nat.lt_of_succ_le h1) h2)
    rw [hW] at hdiff
    simp only [wealth] at hdiff
    linarith
  · left
    push Not at hex
    exact ⟨hex, Finset.sum_eq_zero fun k hk => by
      rw [Q.G_nil P (hex k (Finset.mem_range.1 hk)), mul_zero]⟩

/-- The plausible assessments of an account's trader are at least `−1`. -/
theorem Hyp.bddBelow (h : Q.Hyp P DP η z r) {ε : ℚ} (hε : 0 < ε) (hε' : ε ≤ 1 / 6) :
    BddBelow ((Q.trader ε).plausibleAssessments P DP) := by
  refine ⟨-1, ?_⟩
  rintro x ⟨n, v, hv, rfl⟩
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hεr' : (ε : ℝ) ≤ 1 / 6 := cast_le_sixth hε'
  rcases h.nw_decomp ε hv with ⟨_, h0⟩ | ⟨m, _, _, _, hm⟩
  · rw [h0]
    norm_num
  · rw [hm]
    have hW := h.wealth_pos hε hε' m
    have hg := h.world_ge m v
    nlinarith [mul_nonneg (mul_nonneg hεr.le hW.le) (by linarith : (0:ℝ) ≤ Q.G P m v.payout + 3),
      mul_nonneg (sub_nonneg.2 hεr') hW.le]

/-- **If the account's trader does not exploit the market, its settled wealth is bounded.** -/
theorem Hyp.wealth_bdd (h : Q.Hyp P DP η z r) {ε : ℚ} (hε : 0 < ε) (hε' : ε ≤ 1 / 6)
    (hne : ¬ (Q.trader ε).Exploits P DP) : ∃ C : ℝ, ∀ m, Q.wealth P ε m ≤ C := by
  have habove : BddAbove ((Q.trader ε).plausibleAssessments P DP) := by
    by_contra hc
    exact hne ⟨h.bddBelow hε hε', hc⟩
  obtain ⟨C, hC⟩ := habove
  refine ⟨2 * (C + 1), fun m => ?_⟩
  classical
  have hex := h.active m
  have hmk : m ≤ Nat.find hex := (Nat.find_spec hex).1
  have hk : Q.unit (Nat.find hex) ≠ [] := (Nat.find_spec hex).2
  have hmin : ∀ k', m ≤ k' → k' < Nat.find hex → Q.unit k' = [] := by
    intro k' h1 h2
    by_contra hc
    exact Nat.find_min hex h2 ⟨h1, hc⟩
  rw [← Q.wealth_const P ε hmk hmin]
  obtain ⟨v, hv⟩ := h.consistent (Q.d (Nat.find hex))
  have hx : (Q.trader ε).netWorth P v (Q.d (Nat.find hex)) ≤ C :=
    hC ⟨Q.d (Nat.find hex), v, hv, rfl⟩
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hεr' : (ε : ℝ) ≤ 1 / 6 := cast_le_sixth hε'
  rcases h.nw_decomp ε hv with ⟨h0, _⟩ | ⟨m', hm', _, hmax, hm⟩
  · exact absurd (h0 _ (by rw [Q.epi_at]; exact Nat.lt_succ_self _)) hk
  · rw [Q.epi_at] at hm' hmax
    have hmm : m' = Nat.find hex := by
      by_contra hc
      have hlt : m' < Nat.find hex := by omega
      exact hk (hmax _ hlt (Nat.lt_succ_self _))
    rw [hmm] at hm
    rw [hm] at hx
    have hW := h.wealth_pos hε hε' (Nat.find hex)
    have hg := h.world_ge (Nat.find hex) v
    nlinarith [mul_nonneg (mul_nonneg hεr.le hW.le)
      (by linarith : (0:ℝ) ≤ Q.G P (Nat.find hex) v.payout + 3),
      mul_nonneg (sub_nonneg.2 hεr') hW.le]

/-- Settled wealth is at least the exponential of the sum of first- and second-order terms. -/
theorem Hyp.exp_le_wealth (h : Q.Hyp P DP η z r) {ε : ℚ} (hε : 0 < ε) (hε' : ε ≤ 1 / 6)
    (m : ℕ) : Real.exp (∑ k ∈ Finset.range m,
        ((ε : ℝ) * (z k - 2 * η k) - 2 * ((ε : ℝ) * (z k - 2 * η k)) ^ 2)) ≤
      Q.wealth P ε m := by
  induction m with
  | zero => simp [wealth]
  | succ m ih =>
      have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
      have hεr' : (ε : ℝ) ≤ 1 / 6 := cast_le_sixth hε'
      have hu : -3 ≤ z m - 2 * η m := by
        have := h.z_ge m
        have := h.η_le_one m
        linarith
      have ht : -(1 / 2) ≤ (ε : ℝ) * (z m - 2 * η m) := by nlinarith
      have h1 := exp_lower ht
      have h2 : 1 + (ε : ℝ) * (z m - 2 * η m) ≤ 1 + (ε : ℝ) * Q.rgain P m := by
        have := mul_le_mul_of_nonneg_left (h.rgain_ge m) hεr.le
        linarith
      rw [Finset.sum_range_succ, Real.exp_add]
      simp only [wealth]
      exact mul_le_mul ih (h1.trans h2) (Real.exp_pos _).le (h.wealth_pos hε hε' m).le

/-- **The wealth bound of an account, in sums**: if its trader does not exploit the market,
`ε` times the sum of the signed errors before `m` is at most a constant plus `4 ε²` times the
number of realised occasions. -/
theorem Hyp.sum_le (h : Q.Hyp P DP η z r) {ε : ℚ} (hε : 0 < ε) (hε' : ε ≤ 1 / 6)
    (hne : ¬ (Q.trader ε).Exploits P DP) :
    ∃ C : ℝ, ∀ m, (ε : ℝ) * ∑ k ∈ Finset.range m, z k ≤ C + 4 * (ε : ℝ) ^ 2 * cnt r m := by
  obtain ⟨W, hW⟩ := h.wealth_bdd hε hε' hne
  obtain ⟨H, hH⟩ := h.floor_summable
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  refine ⟨Real.log W + (2 * (ε : ℝ) + 16 * (ε : ℝ) ^ 2) * max H 0, fun m => ?_⟩
  have hexp := (h.exp_le_wealth hε hε' m).trans (hW m)
  have hlog : ∑ k ∈ Finset.range m,
        ((ε : ℝ) * (z k - 2 * η k) - 2 * ((ε : ℝ) * (z k - 2 * η k)) ^ 2) ≤ Real.log W := by
    have := Real.log_le_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at this
  have hterm : ∀ k ∈ Finset.range m,
      (ε : ℝ) * z k - 4 * (ε : ℝ) ^ 2 * ι r k - (2 * (ε : ℝ) + 16 * (ε : ℝ) ^ 2) * η k ≤
        (ε : ℝ) * (z k - 2 * η k) - 2 * ((ε : ℝ) * (z k - 2 * η k)) ^ 2 := by
    intro k _
    have hz2 := h.z_sq k
    have hη0 := h.η_nonneg k
    have hη1 := h.η_le_one k
    have hηsq : η k ^ 2 ≤ η k := by nlinarith
    have h1 : (z k - 2 * η k) ^ 2 ≤ 2 * ι r k + 8 * η k := by
      nlinarith [sq_nonneg (z k + 2 * η k)]
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (ε : ℝ))
    have e : ((ε : ℝ) * (z k - 2 * η k)) ^ 2 = (ε : ℝ) ^ 2 * (z k - 2 * η k) ^ 2 := by ring
    rw [e]
    linarith
  have hsum := Finset.sum_le_sum hterm
  have hsplit : ∑ k ∈ Finset.range m, ((ε : ℝ) * z k - 4 * (ε : ℝ) ^ 2 * ι r k -
          (2 * (ε : ℝ) + 16 * (ε : ℝ) ^ 2) * η k) =
      (ε : ℝ) * ∑ k ∈ Finset.range m, z k - 4 * (ε : ℝ) ^ 2 * cnt r m -
        (2 * (ε : ℝ) + 16 * (ε : ℝ) ^ 2) * ∑ k ∈ Finset.range m, η k := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
    rfl
  rw [hsplit] at hsum
  have hHm : ∑ k ∈ Finset.range m, η k ≤ max H 0 := (hH m).trans (le_max_left _ _)
  have hcoef : 0 ≤ 2 * (ε : ℝ) + 16 * (ε : ℝ) ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hHm hcoef
  linarith

end Acct

/-! ## From sums to averages -/

theorem savg_def (s : ℕ → Bool) (x : ℕ → ℝ) (n : ℕ) :
    savg s x n = (∑ k ∈ Finset.range n, ι s k * x k) / cnt s n := rfl

/-- If for every small rational `ε` the sum of `x` over the sampled occasions is at most a
constant over `ε` plus `4 ε` times their number, and their number diverges, the average of `x`
over them has `limsup ≤ 0`. -/
theorem limsup_of_sum_le {s : ℕ → Bool} {x : ℕ → ℝ}
    (hdiv : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt s n)
    (h : ∀ ε : ℚ, 0 < ε → ε ≤ 1 / 6 → ∃ C : ℝ, ∀ n,
      (ε : ℝ) * ∑ k ∈ Finset.range n, ι s k * x k ≤ C + 4 * (ε : ℝ) ^ 2 * cnt s n) :
    LimsupLE (savg s x) 0 := by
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
  obtain ⟨C, hC⟩ := h q hq0' hq6'
  obtain ⟨N₀, hN₀⟩ := hdiv (max 1 (C / ((q : ℝ) * (γ / 2))))
  refine ⟨N₀, fun K hK => ?_⟩
  have hcnt := hN₀ K hK
  have hcnt1 : 1 ≤ cnt s K := (le_max_left _ _).trans hcnt
  have hcnt0 : 0 < cnt s K := by linarith
  have hCle : C ≤ cnt s K * ((q : ℝ) * (γ / 2)) :=
    (div_le_iff₀ (mul_pos hq0 (by linarith))).1 ((le_max_right _ _).trans hcnt)
  rw [savg_def, div_le_iff₀ hcnt0]
  have h1 := hC K
  have h2 : (q : ℝ) * ∑ k ∈ Finset.range K, ι s k * x k ≤ (q : ℝ) * ((0 + γ) * cnt s K) := by
    nlinarith [mul_nonneg (mul_nonneg hq0.le hcnt0.le) (sub_nonneg.2 hq8.le)]
  exact le_of_mul_le_mul_left h2 hq0

/-- A bounded nonnegative sequence tending to zero has averages over the sampled occasions
tending to zero, when their number diverges. -/
theorem savg_vanish {s : ℕ → Bool} {e : ℕ → ℝ} (he1 : ∀ k, e k ≤ 1)
    (hlim : ∀ γ > 0, ∃ K : ℕ, ∀ k ≥ K, e k ≤ γ)
    (hdiv : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt s n) : LimsupLE (savg s e) 0 := by
  intro γ hγ
  obtain ⟨K, hK⟩ := hlim (γ / 2) (by linarith)
  obtain ⟨N₀, hN₀⟩ := hdiv (max 1 ((K : ℝ) / (γ / 2)))
  refine ⟨N₀, fun n hn => ?_⟩
  have hcnt := hN₀ n hn
  have hcnt1 : 1 ≤ cnt s n := (le_max_left _ _).trans hcnt
  have hcnt0 : 0 < cnt s n := by linarith
  have hKle : (K : ℝ) ≤ cnt s n * (γ / 2) :=
    (div_le_iff₀ (by linarith)).1 ((le_max_right _ _).trans hcnt)
  have hterm : ∀ k ∈ Finset.range n,
      ι s k * e k ≤ (if k < K then (1 : ℝ) else 0) + γ / 2 * ι s k := by
    intro k _
    have hι0 := ι_nonneg s k
    have hι1 := Bet.ι_le_one s k
    by_cases hk : k < K
    · rw [if_pos hk]
      nlinarith [mul_nonneg hι0 (sub_nonneg.2 (he1 k)), he1 k,
        mul_nonneg (by linarith : (0 : ℝ) ≤ γ / 2) hι0]
    · rw [if_neg hk]
      have := hK k (by omega)
      nlinarith [mul_nonneg hι0 (sub_nonneg.2 this)]
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hbool : ∑ k ∈ Finset.range n, (if k < K then (1 : ℝ) else 0) ≤ K := by
    rw [Finset.sum_boole]
    have : ((Finset.range n).filter (fun k => k < K)).card ≤ (Finset.range K).card :=
      Finset.card_le_card (fun k hk => Finset.mem_range.2 (Finset.mem_filter.1 hk).2)
    rw [Finset.card_range] at this
    exact_mod_cast this
  have hc : ∑ k ∈ Finset.range n, ι s k = cnt s n := rfl
  rw [hc] at hsum
  rw [savg_def, div_le_iff₀ hcnt0]
  linarith

/-- The average over thresholds of the unit gains is at least the called-off payoff of the
threshold average less twice the floor. -/
theorem avg_gain_ge (up : Bool) {m : ℕ} (hm : 0 < m) {b η qr : ℝ} (a qy : ℕ → ℝ)
    (ha : ∀ t, t < m → 0 ≤ a t) (hb : 0 ≤ b) (hη : 0 < η) (hqr : 0 ≤ qr)
    (hqy : ∀ t, t < m → qy t ≤ 1) :
    sg up * (qr * (1 / (m : ℝ) * ∑ t ∈ Finset.range m, qy t -
        1 / (m : ℝ) * ∑ t ∈ Finset.range m, fc (a t) b η)) - 2 * η ≤
      1 / (m : ℝ) * ∑ t ∈ Finset.range m, gain up (a t) b η (qr * qy t) qr := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hsum : ∑ t ∈ Finset.range m, ((sg up * qr) * (qy t - fc (a t) b η) - 2 * η) ≤
      ∑ t ∈ Finset.range m, gain up (a t) b η (qr * qy t) qr :=
    Finset.sum_le_sum fun t ht => by
      have := gain_ge up (wφ := qy t) (ha t (Finset.mem_range.1 ht)) hb hη hqr
        (hqy t (Finset.mem_range.1 ht))
      linarith [mul_assoc (sg up) qr (qy t - fc (a t) b η)]
  rw [sum_affine, Finset.sum_sub_distrib] at hsum
  have key : sg up * (qr * (1 / (m : ℝ) * ∑ t ∈ Finset.range m, qy t -
        1 / (m : ℝ) * ∑ t ∈ Finset.range m, fc (a t) b η)) - 2 * η =
      1 / (m : ℝ) * ((sg up * qr) * (∑ t ∈ Finset.range m, qy t -
        ∑ t ∈ Finset.range m, fc (a t) b η) - m * (2 * η)) := by
    field_simp
  rw [key]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

theorem payout_of_iff {v : PCWorld} {χ : Sentence} {b : Bool} (h : v.Holds χ ↔ b = true) :
    v.payout χ = ((qi b : ℚ) : ℝ) := by
  cases b
  · have : ¬ v.Holds χ := fun hh => Bool.false_ne_true (h.1 hh)
    simp [PCWorld.payout, this, qi]
  · have : v.Holds χ := h.2 rfl
    simp [PCWorld.payout, this, qi]

/-! ## A quantity in `[0, 1]`: one aggregate threshold portfolio per episode -/

/-- **A family of called-off bets on a quantity in `[0, 1]`.**  Episode `k` has a condition
`ψ k`, a mesh `mesh k ≥ 1` and threshold sentences `φ k t`, `t < mesh k`; `r k` records whether
the condition is realised and `y k t` whether threshold `t` holds.  Every sentence of episode
`k` is settled by stage `d (k + lag + 1)`. -/
structure TBet where
  /-- The forecast day of episode `k`. -/
  d : ℕ → ℕ
  d_strictMono : StrictMono d
  /-- The number of thresholds at episode `k`. -/
  mesh : ℕ → ℕ
  mesh_pos : ∀ k, 0 < mesh k
  /-- The condition of episode `k`. -/
  ψ : ℕ → Sentence
  /-- Threshold `t` of the quantity of episode `k`. -/
  φ : ℕ → ℕ → Sentence
  /-- The floor on the condition's price at episode `k`. -/
  η : ℕ → ℚ
  η_pos : ∀ k, 0 < η k
  η_le_one : ∀ k, η k ≤ 1
  /-- Whether the condition of episode `k` is realised. -/
  r : ℕ → Bool
  /-- Whether threshold `t` of episode `k` holds. -/
  y : ℕ → ℕ → Bool
  /-- The settlement lag, in episodes. -/
  lag : ℕ

namespace TBet

variable (T : TBet)

/-- Threshold `t` as a family of binary bets. -/
def bet (t : ℕ) : Bet where
  d := T.d
  φ := fun k => T.φ k t
  ψ := T.ψ
  η := T.η
  r := T.r
  y := fun k => T.y k t
  d_strictMono := T.d_strictMono
  η_pos := T.η_pos
  η_le_one := T.η_le_one

theorem ηr_pos (k : ℕ) : (0 : ℝ) < (T.η k : ℝ) := by exact_mod_cast T.η_pos k

theorem ηr_le_one (k : ℕ) : (T.η k : ℝ) ≤ 1 := by exact_mod_cast T.η_le_one k

theorem meshr_pos (k : ℕ) : (0 : ℝ) < (T.mesh k : ℝ) := by exact_mod_cast T.mesh_pos k

/-- The two unit trades of threshold `t`, each scaled by `1 / mesh k`, with the truth values
their sentences turn out to have. -/
def pair (up : Bool) (k t : ℕ) : List (EF × Sentence × Bool) :=
  if up = true then
    [(EF.mul (EF.const (1 / (T.mesh k : ℚ))) ((T.bet t).eGt k), T.φ k t ⋏ T.ψ k,
        T.y k t && T.r k),
     (eNeg (EF.mul (EF.mul (EF.const (1 / (T.mesh k : ℚ))) ((T.bet t).eGt k))
        ((T.bet t).eFc k)), T.ψ k, T.r k)]
  else
    [(eNeg (EF.const (1 / (T.mesh k : ℚ))), T.φ k t ⋏ T.ψ k, T.y k t && T.r k),
     (EF.mul (EF.const (1 / (T.mesh k : ℚ))) ((T.bet t).eFc k), T.ψ k, T.r k)]

/-- **The aggregate threshold portfolio** of episode `k`: the unit trades of its first `n`
thresholds. -/
def units (up : Bool) (k : ℕ) : ℕ → List (EF × Sentence × Bool)
  | 0 => []
  | t + 1 => T.pair up k t ++ units up k t

theorem rank_pair (up : Bool) (k t : ℕ) : ∀ p ∈ T.pair up k t, p.1.rank ≤ T.d k := by
  have hG : ((T.bet t).eGt k).rank ≤ T.d k := (T.bet t).rank_eGt (le_refl _)
  have hF : ((T.bet t).eFc k).rank ≤ T.d k := (T.bet t).rank_eFc (le_refl _)
  intro p hp
  cases up
  · simp only [pair, Bool.false_eq_true, if_false, List.mem_cons, List.mem_nil_iff,
      or_false] at hp
    rcases hp with rfl | rfl
    · exact rk_neg (rk_const _ _)
    · exact rk_mul (rk_const _ _) hF
  · simp only [pair, if_true, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact rk_mul (rk_const _ _) hG
    · exact rk_neg (rk_mul (rk_mul (rk_const _ _) hG) hF)

theorem mem_pair {up : Bool} {k t : ℕ} {p : EF × Sentence × Bool} (hp : p ∈ T.pair up k t) :
    (p.2.1 = T.φ k t ⋏ T.ψ k ∧ p.2.2 = (T.y k t && T.r k)) ∨
      (p.2.1 = T.ψ k ∧ p.2.2 = T.r k) := by
  cases up
  · simp only [pair, Bool.false_eq_true, if_false, List.mem_cons, List.mem_nil_iff,
      or_false] at hp
    rcases hp with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · simp only [pair, if_true, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

theorem mem_units {up : Bool} {k : ℕ} {p : EF × Sentence × Bool} :
    ∀ n : ℕ, p ∈ T.units up k n → ∃ t, t < n ∧ p ∈ T.pair up k t
  | 0, hp => by simp [units] at hp
  | n + 1, hp => by
      have hp' : p ∈ T.pair up k n ++ T.units up k n := hp
      rcases List.mem_append.1 hp' with h | h
      · exact ⟨n, Nat.lt_succ_self _, h⟩
      · obtain ⟨t, ht, hpt⟩ := mem_units n h
        exact ⟨t, Nat.lt_succ_of_lt ht, hpt⟩

theorem units_ne_nil (up : Bool) (k : ℕ) {n : ℕ} (h : 0 < n) : T.units up k n ≠ [] := by
  cases n with
  | zero => omega
  | succ n =>
      show T.pair up k n ++ T.units up k n ≠ []
      cases up <;> simp [pair]

variable (P : History)

/-- The price of threshold `t` jointly with the condition, at the forecast day. -/
noncomputable def a (k t : ℕ) : ℝ := P (T.d k) (T.φ k t ⋏ T.ψ k)

/-- The condition's price at the forecast day. -/
noncomputable def b (k : ℕ) : ℝ := P (T.d k) (T.ψ k)

theorem bet_fc (k t : ℕ) : (T.bet t).forecast P k = fc (T.a P k t) (T.b P k) (T.η k) := rfl

theorem bet_gt (k t : ℕ) :
    ((T.bet t).eGt k).denote P = gt (T.a P k t) (T.b P k) (T.η k) := (T.bet t).den_eGt P k

theorem lval_pair (up : Bool) (w : Sentence → ℝ) (k t : ℕ) :
    lval P (T.d k) w (T.pair up k t) =
      1 / (T.mesh k : ℝ) *
        gain up (T.a P k t) (T.b P k) (T.η k) (w (T.φ k t ⋏ T.ψ k)) (w (T.ψ k)) := by
  cases up
  · simp only [pair, lval, Bool.false_eq_true, if_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, d_neg, d_mul, d_const, Bet.den_eFc, bet_fc, gain, a, b]
    push_cast
    ring
  · simp only [pair, lval, if_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      d_neg, d_mul, d_const, Bet.den_eFc, bet_fc, bet_gt, gain, a, b]
    push_cast
    ring

theorem rval_pair (up : Bool) (k t : ℕ) :
    rval P (T.d k) (T.pair up k t) =
      1 / (T.mesh k : ℝ) *
        gain up (T.a P k t) (T.b P k) (T.η k)
          (((qi (T.r k) : ℚ) : ℝ) * ((qi (T.y k t) : ℚ) : ℝ)) ((qi (T.r k) : ℚ) : ℝ) := by
  cases up
  · simp only [pair, rval, Bool.false_eq_true, if_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, d_neg, d_mul, d_const, Bet.den_eFc, bet_fc, gain, a, b,
      qi_and]
    push_cast
    ring
  · simp only [pair, rval, if_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      d_neg, d_mul, d_const, Bet.den_eFc, bet_fc, bet_gt, gain, a, b, qi_and]
    push_cast
    ring

theorem lval_units (up : Bool) (w : Sentence → ℝ) (k : ℕ) :
    ∀ n : ℕ, lval P (T.d k) w (T.units up k n) =
      1 / (T.mesh k : ℝ) * ∑ t ∈ Finset.range n,
        gain up (T.a P k t) (T.b P k) (T.η k) (w (T.φ k t ⋏ T.ψ k)) (w (T.ψ k))
  | 0 => by
      show lval P (T.d k) w [] = _
      rw [lval_nil]
      simp
  | n + 1 => by
      show lval P (T.d k) w (T.pair up k n ++ T.units up k n) = _
      rw [lval_append, T.lval_pair, lval_units up w k n, Finset.sum_range_succ]
      ring

theorem rval_units (up : Bool) (k : ℕ) :
    ∀ n : ℕ, rval P (T.d k) (T.units up k n) =
      1 / (T.mesh k : ℝ) * ∑ t ∈ Finset.range n,
        gain up (T.a P k t) (T.b P k) (T.η k)
          (((qi (T.r k) : ℚ) : ℝ) * ((qi (T.y k t) : ℚ) : ℝ)) ((qi (T.r k) : ℚ) : ℝ)
  | 0 => by
      show rval P (T.d k) [] = _
      rw [rval_nil]
      simp
  | n + 1 => by
      show rval P (T.d k) (T.pair up k n ++ T.units up k n) = _
      rw [rval_append, T.rval_pair, rval_units up k n, Finset.sum_range_succ]
      ring

/-- The threshold average of the quantity of episode `k`: within `1 / mesh k` of it. -/
noncomputable def Ym (k : ℕ) : ℝ :=
  1 / (T.mesh k : ℝ) * ∑ t ∈ Finset.range (T.mesh k), ((qi (T.y k t) : ℚ) : ℝ)

/-- **The forecast** of episode `k`: the average over thresholds of the floored, capped
conditional prices on day `d k`. -/
noncomputable def forecast (k : ℕ) : ℝ :=
  1 / (T.mesh k : ℝ) * ∑ t ∈ Finset.range (T.mesh k), fc (T.a P k t) (T.b P k) (T.η k)

/-- The signed forecast error on a realised occasion, zero elsewhere. -/
noncomputable def z (up : Bool) (k : ℕ) : ℝ :=
  sg up * (ι T.r k * (T.Ym k - T.forecast P k))

theorem Ym_mem (k : ℕ) : 0 ≤ T.Ym k ∧ T.Ym k ≤ 1 :=
  ⟨avg_ge (T.mesh_pos k) (fun _ _ => qi_nonneg _), avg_le (T.mesh_pos k) (fun _ _ => qi_le_one _)⟩

/-- **One settlement account**: account `j` bets the aggregate portfolio at the episodes
congruent to `j` modulo `lag + 1`. -/
def acct (up : Bool) (j : ℕ) : Acct where
  d := T.d
  d_strictMono := T.d_strictMono
  unit := fun k => if k % (T.lag + 1) = j then T.units up k (T.mesh k) else []
  rank_unit := fun k p hp => by
    have hp' : p ∈ (if k % (T.lag + 1) = j then T.units up k (T.mesh k) else []) := hp
    by_cases hk : k % (T.lag + 1) = j
    · rw [if_pos hk] at hp'
      obtain ⟨t, _, hpt⟩ := T.mem_units _ hp'
      exact T.rank_pair up k t p hpt
    · rw [if_neg hk] at hp'
      simp at hp'

theorem acct_unit_pos {up : Bool} {j k : ℕ} (h : k % (T.lag + 1) = j) :
    (T.acct up j).unit k = T.units up k (T.mesh k) := if_pos h

theorem acct_unit_neg {up : Bool} {j k : ℕ} (h : ¬ k % (T.lag + 1) = j) :
    (T.acct up j).unit k = [] := if_neg h

/-- **The hypotheses on the market and the deductive process.** -/
structure Hyp (DP : DeductiveProcess) : Prop where
  /-- The floor has bounded partial sums. -/
  floor_summable : ∃ H : ℝ, ∀ n, ∑ k ∈ Finset.range n, (T.η k : ℝ) ≤ H
  /-- The prices used at a forecast day are nonnegative. -/
  price_nonneg : ∀ k, 0 ≤ T.b P k ∧ ∀ t, t < T.mesh k → 0 ≤ T.a P k t
  /-- **Settlement within the lag**: every world consistent with stage `d (k + lag + 1)` gives
  the condition and each threshold's joint sentence their realised values. -/
  settled : ∀ k (v : PCWorld), v.ConsistentWith (DP.D (T.d (k + T.lag + 1))) →
    (v.Holds (T.ψ k) ↔ T.r k = true) ∧
      ∀ t, t < T.mesh k → (v.Holds (T.φ k t ⋏ T.ψ k) ↔ (T.y k t = true ∧ T.r k = true))
  /-- Every stage of the deductive process has a consistent world. -/
  consistent : ∀ n, ∃ v : PCWorld, v.ConsistentWith (DP.D n)

variable {T P} {DP : DeductiveProcess}

theorem Hyp.forecast_mem (h : T.Hyp P DP) (k : ℕ) : 0 ≤ T.forecast P k ∧ T.forecast P k ≤ 1 :=
  ⟨avg_ge (T.mesh_pos k) (fun t ht => fc_nonneg ((h.price_nonneg k).2 t ht) (T.ηr_pos k)),
    avg_le (T.mesh_pos k) (fun _ _ => fc_le_one _ _ _)⟩

theorem Hyp.z_sq (h : T.Hyp P DP) (up : Bool) (k : ℕ) : T.z P up k ^ 2 ≤ ι T.r k := by
  obtain ⟨h0, h1⟩ := h.forecast_mem k
  obtain ⟨hy0, hy1⟩ := T.Ym_mem k
  have hr0 := ι_nonneg T.r k
  have hx : (T.Ym k - T.forecast P k) ^ 2 ≤ 1 := by nlinarith
  have e : T.z P up k ^ 2 =
      (sg up * sg up) * ((ι T.r k * ι T.r k) * (T.Ym k - T.forecast P k) ^ 2) := by
    unfold z
    ring
  rw [e, sg_mul_self, Bet.ι_sq, one_mul]
  nlinarith

/-- Each settlement account meets the hypotheses of an account. -/
theorem Hyp.acctHyp (h : T.Hyp P DP) (up : Bool) {j : ℕ} (hj : j < T.lag + 1) :
    (T.acct up j).Hyp P DP (fun k => (T.η k : ℝ))
      (fun k => if k % (T.lag + 1) = j then T.z P up k else 0)
      (fun k => T.r k && decide (k % (T.lag + 1) = j)) where
  floor_summable := h.floor_summable
  η_nonneg := fun k => (T.ηr_pos k).le
  η_le_one := T.ηr_le_one
  z_sq := fun k => by
    show (if k % (T.lag + 1) = j then T.z P up k else 0) ^ 2 ≤
      ι (fun k => T.r k && decide (k % (T.lag + 1) = j)) k
    by_cases hk : k % (T.lag + 1) = j
    · have e : ι (fun k => T.r k && decide (k % (T.lag + 1) = j)) k = ι T.r k := by
        simp [ι, hk]
      rw [if_pos hk, e]
      exact h.z_sq up k
    · rw [if_neg hk]
      nlinarith [ι_nonneg (fun k => T.r k && decide (k % (T.lag + 1) = j)) k]
  rgain_ge := fun k => by
    show (if k % (T.lag + 1) = j then T.z P up k else 0) - 2 * (T.η k : ℝ) ≤
      rval P (T.d k) ((T.acct up j).unit k)
    by_cases hk : k % (T.lag + 1) = j
    · rw [if_pos hk, T.acct_unit_pos hk, T.rval_units]
      have := avg_gain_ge up (T.mesh_pos k) (b := T.b P k) (η := (T.η k : ℝ))
        (qr := ((qi (T.r k) : ℚ) : ℝ)) (fun t => T.a P k t) (fun t => ((qi (T.y k t) : ℚ) : ℝ))
        (h.price_nonneg k).2 (h.price_nonneg k).1 (T.ηr_pos k) (qi_nonneg _)
        (fun t _ => qi_le_one _)
      unfold z Ym forecast
      rw [← qi_cast T.r k]
      exact this
    · rw [if_neg hk, T.acct_unit_neg hk, rval_nil]
      linarith [T.ηr_pos k]
  world_ge := fun k v => by
    show -3 ≤ lval P (T.d k) v.payout ((T.acct up j).unit k)
    by_cases hk : k % (T.lag + 1) = j
    · rw [T.acct_unit_pos hk, T.lval_units]
      refine avg_ge (T.mesh_pos k) (fun t ht => ?_)
      rw [Bet.payout_and]
      exact gain_ge_neg_three up ((h.price_nonneg k).2 t ht) (h.price_nonneg k).1 (T.ηr_pos k)
        (T.ηr_le_one k) (payout_mem_Icc v _).1 (payout_mem_Icc v _).2 (payout_mem_Icc v _).1
        (payout_mem_Icc v _).2
    · rw [T.acct_unit_neg hk, lval_nil]
      norm_num
  settled := fun k k' hkk' hk' v hv p hp => by
    have hk'j : k' % (T.lag + 1) = j := by
      by_contra hc
      exact hk' (T.acct_unit_neg hc)
    by_cases hkj : k % (T.lag + 1) = j
    · rw [T.acct_unit_pos hkj] at hp
      obtain ⟨t, ht, hpt⟩ := T.mem_units _ hp
      have hle : T.d (k + T.lag + 1) ≤ T.d k' := T.d_strictMono.monotone (spaced hkj hk'j hkk')
      have hv' : v.ConsistentWith (DP.D (T.d (k + T.lag + 1))) :=
        fun χ hχ => hv χ (DP.mono_le hle hχ)
      obtain ⟨h1, h2⟩ := h.settled k v hv'
      rcases T.mem_pair hpt with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]
        exact payout_of_iff ((h2 t ht).trans (by simp))
      · rw [e1, e2]
        exact payout_of_iff h1
    · rw [T.acct_unit_neg hkj] at hp
      simp at hp
  consistent := h.consistent
  active := fun m => by
    have hmod : (j + m * (T.lag + 1)) % (T.lag + 1) = j := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    refine ⟨j + m * (T.lag + 1),
      le_trans (Nat.le_mul_of_pos_right m (Nat.succ_pos _)) (Nat.le_add_left _ _), ?_⟩
    rw [T.acct_unit_pos hmod]
    exact T.units_ne_nil up _ (T.mesh_pos _)

/-- **The wealth bound for a quantity in `[0, 1]` settled within the lag.**  If none of the
`lag + 1` account traders of side `up` and stake fraction `ε` exploits the market, `ε` times
the sum of the signed errors of the aggregate forecast before `n` is at most a constant plus
`4 ε²` times the number of realised occasions.  No hypothesis on that number. -/
theorem Hyp.sum_le (h : T.Hyp P DP) (up : Bool) {ε : ℚ} (hε : 0 < ε) (hε' : ε ≤ 1 / 6)
    (hne : ∀ j, j < T.lag + 1 → ¬ ((T.acct up j).trader ε).Exploits P DP) :
    ∃ C : ℝ, ∀ n, (ε : ℝ) * ∑ k ∈ Finset.range n, T.z P up k ≤
      C + 4 * (ε : ℝ) ^ 2 * cnt T.r n := by
  have hj : ∀ j : Fin (T.lag + 1), ∃ C : ℝ, ∀ n,
      (ε : ℝ) * ∑ k ∈ Finset.range n, (if k % (T.lag + 1) = j.val then T.z P up k else 0) ≤
        C + 4 * (ε : ℝ) ^ 2 * cnt (fun k => T.r k && decide (k % (T.lag + 1) = j.val)) n :=
    fun j => (h.acctHyp up j.isLt).sum_le hε hε' (hne j.val j.isLt)
  choose C hC using hj
  refine ⟨∑ j, C j, fun n => ?_⟩
  have hfin : ∀ k : ℕ, ∀ f : Fin (T.lag + 1) → ℝ,
      (∀ j : Fin (T.lag + 1), ¬ k % (T.lag + 1) = j.val → f j = 0) →
      ∑ j, f j = f ⟨k % (T.lag + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ := by
    intro k f hf
    rw [Finset.sum_eq_single (⟨k % (T.lag + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (T.lag + 1))]
    · intro j _ hjne
      exact hf j (fun hh => hjne (Fin.ext hh.symm))
    · intro hh
      exact absurd (Finset.mem_univ _) hh
  have hz : ∑ j : Fin (T.lag + 1), ∑ k ∈ Finset.range n,
      (if k % (T.lag + 1) = j.val then T.z P up k else 0) =
      ∑ k ∈ Finset.range n, T.z P up k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hfin k _ (fun j hjk => if_neg hjk)]
    exact if_pos rfl
  have hc : ∑ j : Fin (T.lag + 1),
      cnt (fun k => T.r k && decide (k % (T.lag + 1) = j.val)) n = cnt T.r n := by
    unfold cnt M
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hfin k _ (fun j hjk => by simp [ι, hjk])]
    simp [ι]
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hC j n)
  rw [← Finset.mul_sum, hz, Finset.sum_add_distrib, ← Finset.mul_sum, hc] at hsum
  exact hsum

/-- The thresholds read the quantity `Y`: on a realised occasion, threshold `t` holds exactly
when `Y k > t / mesh k`. -/
def Reads (T : TBet) (Y : ℕ → ℝ) : Prop :=
  ∀ k, T.r k = true → ∀ t, t < T.mesh k → (T.y k t = true ↔ (t : ℝ) / (T.mesh k : ℝ) < Y k)

/-- The mesh error: the threshold average exceeds the quantity by at most `1 / mesh k`. -/
theorem Reads.Ym_sub {Y : ℕ → ℝ} (h : T.Reads Y) {k : ℕ} (hk : T.r k = true) (h0 : 0 ≤ Y k)
    (h1 : Y k ≤ 1) : 0 ≤ T.Ym k - Y k ∧ T.Ym k - Y k ≤ 1 / (T.mesh k : ℝ) := by
  have hm := T.meshr_pos k
  have hu : 0 ≤ Y k * (T.mesh k : ℝ) := mul_nonneg h0 hm.le
  have hf : ∀ t, t < T.mesh k → ((qi (T.y k t) : ℚ) : ℝ) =
      if (t : ℝ) < Y k * (T.mesh k : ℝ) then 1 else 0 := by
    intro t ht
    have hiff := h k hk t ht
    rw [div_lt_iff₀ hm] at hiff
    by_cases hy : T.y k t = true
    · rw [if_pos (hiff.1 hy), hy]
      simp [qi]
    · have hy' : T.y k t = false := by simpa using hy
      rw [if_neg (fun hh => hy (hiff.2 hh)), hy']
      simp [qi]
  obtain ⟨_, i2, _, i4⟩ := thr_count hu hf (T.mesh k) le_rfl
  have hle : Y k * (T.mesh k : ℝ) ≤ (T.mesh k : ℝ) := by nlinarith
  have i2' := i2 hle
  have e : T.Ym k = (∑ t ∈ Finset.range (T.mesh k), ((qi (T.y k t) : ℚ) : ℝ)) / (T.mesh k : ℝ) := by
    unfold Ym
    ring
  rw [e]
  constructor
  · rw [sub_nonneg, le_div_iff₀ hm]
    exact i2'
  · rw [sub_le_iff_le_add, div_le_iff₀ hm]
    have e2 : (1 / (T.mesh k : ℝ) + Y k) * (T.mesh k : ℝ) = Y k * (T.mesh k : ℝ) + 1 := by
      rw [add_mul, one_div, inv_mul_cancel₀ hm.ne']
      ring
    rw [e2]
    exact i4

end TBet

/-! ## A menu -/

/-- With the realised occasions of slot `c` being the sampled occasions at which the choice is
`c`, the slot indicators sum to the sample's. -/
theorem sum_ι_menu {A : Type*} [Fintype A] [DecidableEq A] {s : ℕ → Bool} {a : ℕ → A}
    {r : A → ℕ → Bool} (hr : ∀ c k, r c k = true ↔ (s k = true ∧ a k = c)) (k : ℕ) :
    ∑ c, ι (r c) k = ι s k := by
  by_cases hs : s k = true
  · rw [Finset.sum_eq_single (a k)]
    · rw [ι_of_true ((hr (a k) k).2 ⟨hs, rfl⟩), ι_of_true hs]
    · intro c _ hc
      have : r c k = false := by
        cases hrc : r c k with
        | false => rfl
        | true => exact absurd ((hr c k).1 hrc).2.symm hc
      exact ι_of_false this
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have hs' : s k = false := by simpa using hs
    rw [ι_of_false hs']
    refine Finset.sum_eq_zero fun c _ => ?_
    have : r c k = false := by
      cases hrc : r c k with
      | false => rfl
      | true => exact absurd ((hr c k).1 hrc).1 hs
    exact ι_of_false this

/-- The wealth bounds of the slots add up to one for the sample. -/
theorem menu_sum_le {A : Type*} [Fintype A] [DecidableEq A] {s : ℕ → Bool} {a : ℕ → A}
    {r : A → ℕ → Bool} (hr : ∀ c k, r c k = true ↔ (s k = true ∧ a k = c))
    {zc : A → ℕ → ℝ} {x : ℕ → ℝ} (hz : ∀ c k, zc c k = ι (r c) k * x k) {ε : ℝ}
    (h : ∀ c, ∃ C : ℝ, ∀ n,
      ε * ∑ k ∈ Finset.range n, zc c k ≤ C + 4 * ε ^ 2 * cnt (r c) n) :
    ∃ C : ℝ, ∀ n, ε * ∑ k ∈ Finset.range n, ι s k * x k ≤ C + 4 * ε ^ 2 * cnt s n := by
  choose C hC using h
  refine ⟨∑ c, C c, fun n => ?_⟩
  have hzs : ∑ c, ∑ k ∈ Finset.range n, zc c k = ∑ k ∈ Finset.range n, ι s k * x k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sum_ι_menu hr k, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => hz c k
  have hcs : ∑ c, cnt (r c) n = cnt s n := by
    unfold cnt M
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => sum_ι_menu hr k
  have hsum := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => hC c n)
  rw [← Finset.mul_sum, hzs, Finset.sum_add_distrib, ← Finset.mul_sum, hcs] at hsum
  exact hsum

/-- **The lemma for a menu, one side, on threshold averages.**  Slots `c : A`, each with its
family of bets; the condition of slot `c` is realised exactly on the sampled occasions at which
the choice is `c`.  If no account trader of side `up` of any slot exploits the market, and the
sampled occasions are infinitely many, the average over them of the signed error of the chosen
slot's forecast has `limsup ≤ 0`.  No slot need be chosen infinitely often. -/
theorem menu_bias_le {A : Type*} [Fintype A] [DecidableEq A] (Tm : A → TBet) {P : History}
    {DP : DeductiveProcess} {s : ℕ → Bool} {a : ℕ → A}
    (hr : ∀ c k, (Tm c).r k = true ↔ (s k = true ∧ a k = c))
    (hyp : ∀ c, (Tm c).Hyp P DP)
    (hdiv : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt s n) (up : Bool)
    (hne : ∀ c j, j < (Tm c).lag + 1 → ∀ ε : ℚ, 0 < ε → ε ≤ 1 / 6 →
      ¬ (((Tm c).acct up j).trader ε).Exploits P DP) :
    LimsupLE (savg s (fun k => sg up * ((Tm (a k)).Ym k - (Tm (a k)).forecast P k))) 0 := by
  apply limsup_of_sum_le hdiv
  intro ε hε hε'
  refine menu_sum_le (r := fun c => (Tm c).r) hr (zc := fun c k => (Tm c).z P up k)
    (fun c k => ?_)
    (fun c => (hyp c).sum_le up hε hε' (fun j hj => hne c j hj ε hε hε'))
  show (Tm c).z P up k =
    ι (Tm c).r k * (sg up * ((Tm (a k)).Ym k - (Tm (a k)).forecast P k))
  by_cases hrc : (Tm c).r k = true
  · have hac : a k = c := ((hr c k).1 hrc).2
    rw [hac]
    unfold TBet.z
    ring
  · have hrc' : (Tm c).r k = false := by simpa using hrc
    unfold TBet.z
    rw [ι_of_false hrc']
    ring

/-- **The lemma for a menu and a quantity in `[0, 1]`.**  As `menu_bias_le`, for both sides,
with the thresholds reading a quantity `Y k ∈ [0, 1]` and the mesh error tending to zero: over
the sampled occasions the average of `Y k − forecast k` of the chosen slot has `limsup ≤ 0`,
and so has the average of `forecast k − Y k`. -/
theorem menu_unbiased {A : Type*} [Fintype A] [DecidableEq A] (Tm : A → TBet) {P : History}
    {DP : DeductiveProcess} {s : ℕ → Bool} {a : ℕ → A}
    (hr : ∀ c k, (Tm c).r k = true ↔ (s k = true ∧ a k = c))
    (hyp : ∀ c, (Tm c).Hyp P DP)
    (hdiv : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt s n)
    (hne : ∀ c (up : Bool) j, j < (Tm c).lag + 1 → ∀ ε : ℚ, 0 < ε → ε ≤ 1 / 6 →
      ¬ (((Tm c).acct up j).trader ε).Exploits P DP)
    (Y : ℕ → ℝ) (hY : ∀ k, s k = true → 0 ≤ Y k ∧ Y k ≤ 1) (hreads : ∀ c, (Tm c).Reads Y)
    (hmesh : ∀ γ > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ c, 1 / ((Tm c).mesh k : ℝ) ≤ γ) :
    LimsupLE (savg s (fun k => Y k - (Tm (a k)).forecast P k)) 0 ∧
      LimsupLE (savg s (fun k => (Tm (a k)).forecast P k - Y k)) 0 := by
  have hsub : ∀ k, s k = true → 0 ≤ (Tm (a k)).Ym k - Y k ∧
      (Tm (a k)).Ym k - Y k ≤ 1 / ((Tm (a k)).mesh k : ℝ) := fun k hk =>
    (hreads (a k)).Ym_sub ((hr (a k) k).2 ⟨hk, rfl⟩) (hY k hk).1 (hY k hk).2
  constructor
  · have h := menu_bias_le Tm hr hyp hdiv true (fun c j hj => hne c true j hj)
    refine LimsupLE.of_le (fun n => ?_) h
    refine savg_mono_on (fun k hk => ?_) n
    simp only [sg, if_true]
    linarith [(hsub k hk).1]
  · have h := menu_bias_le Tm hr hyp hdiv false (fun c j hj => hne c false j hj)
    have hv : LimsupLE (savg s (fun k => 1 / ((Tm (a k)).mesh k : ℝ))) 0 :=
      savg_vanish
        (fun k => by
          rw [div_le_one ((Tm (a k)).meshr_pos k)]
          exact_mod_cast (Tm (a k)).mesh_pos k)
        (fun γ hγ => by
          obtain ⟨K, hK⟩ := hmesh γ hγ
          exact ⟨K, fun k hk => hK k hk (a k)⟩) hdiv
    have hadd := h.add hv
    intro γ hγ
    obtain ⟨N₀, hN₀⟩ := hadd γ hγ
    refine ⟨N₀, fun n hn => ?_⟩
    have h1 := hN₀ n hn
    have h2 : savg s (fun k => (Tm (a k)).forecast P k - Y k) n ≤
        savg s (fun k => sg false * ((Tm (a k)).Ym k - (Tm (a k)).forecast P k) +
          1 / ((Tm (a k)).mesh k : ℝ)) n := by
      refine savg_mono_on (fun k hk => ?_) n
      simp only [sg, Bool.false_eq_true, if_false]
      linarith [(hsub k hk).2]
    rw [savg_add] at h2
    linarith

/-! ## The learner: the record sequences, a market, and the test traders -/

/-- **An adviser as a learner over a record.**  Slots `A` with a reference slot, types `J`, a
window `H`.  The record sequences are those of `DesignExploration.Explore`; beside them a market
and a deductive process, and three families of called-off bets, each conditioned on the event
it is tested on: `bS x` on "his proposal is executed and is `x`" for the normalised score;
`bA i x` on "a sampled A-start, and his proposal is `x`" for the loss at coordinate `i`; `bR i`
on "a sampled R-start" for the same loss.  The fields say what the record and the market are
asked to satisfy, among them that none of the test traders exploits the market. -/
structure Learner (A J : Type*) [Fintype A] [DecidableEq A] [Fintype J] (H : ℕ) where
  /-- the penalty `λ` -/
  lam : ℝ
  lam_gt : 1 < lam
  /-- the lower end of her evaluation's range is `−δ` -/
  δ : ℝ
  δ_nonneg : 0 ≤ δ
  /-- the bound on violations in one episode -/
  Nmax : ℕ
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
  V_ge : ∀ k, -δ ≤ V k
  N_le : ∀ k, N k ≤ Nmax
  /-- the loss of type `j` read in episode `k` -/
  L : J → ℕ → ℝ
  L_range : ∀ j k, 0 ≤ L j k ∧ L j k ≤ 1
  /-- the weight of a coordinate -/
  w : J × Fin (H + 1) → ℝ
  w_pos : ∀ i, 0 < w i
  /-- availability of a slot at episode `k` -/
  avail : ℕ → A → Prop
  /-- his proposal -/
  a : ℕ → A
  /-- the reference slot -/
  ref : A
  ref_avail : ∀ k, avail k ref
  /-- **Sampling only where there is something to compare**: at a sampled A-start his proposal
  is not the reference slot. -/
  sA_ne : ∀ k, sA k = true → a k ≠ ref
  /-- the degradation tolerance -/
  α : ℕ → ℝ
  α_nonneg : ∀ k, 0 ≤ α k
  /-- the choice tolerance -/
  ε : ℕ → ℝ
  /-- his market -/
  mkt : History
  /-- his deductive process: the logic and the revealed record -/
  DP : DeductiveProcess
  /-- the score bets, one family per slot -/
  bS : A → TBet
  /-- the loss bets at sampled A-starts, one family per coordinate and slot -/
  bA : J × Fin (H + 1) → A → TBet
  /-- the loss bets at sampled R-starts, one family per coordinate -/
  bR : J × Fin (H + 1) → TBet
  bS_r : ∀ x k, (bS x).r k = true ↔ (P k = true ∧ a k = x)
  bA_r : ∀ i x k, (bA i x).r k = true ↔ (sA k = true ∧ a k = x)
  bR_r : ∀ i k, (bR i).r k = sR k
  bS_reads : ∀ x, (bS x).Reads
    (fun k => (V k - lam * N k + (δ + lam * Nmax)) / (1 + δ + lam * Nmax))
  bA_reads : ∀ i x, (bA i x).Reads (fun k => L i.1 (k + i.2.val))
  bR_reads : ∀ i, (bR i).Reads (fun k => L i.1 (k + i.2.val))
  hS : ∀ x, (bS x).Hyp mkt DP
  hA : ∀ i x, (bA i x).Hyp mkt DP
  hR : ∀ i, (bR i).Hyp mkt DP
  mesh_S : ∀ γ > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ x, 1 / ((bS x).mesh k : ℝ) ≤ γ
  mesh_A : ∀ i, ∀ γ > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ x, 1 / ((bA i x).mesh k : ℝ) ≤ γ
  mesh_R : ∀ i, ∀ γ > 0, ∃ K : ℕ, ∀ k ≥ K, 1 / ((bR i).mesh k : ℝ) ≤ γ
  /-- **None of the test traders exploits his market.** -/
  neS : ∀ x (up : Bool) j, j < (bS x).lag + 1 → ∀ ε : ℚ, 0 < ε → ε ≤ 1 / 6 →
    ¬ (((bS x).acct up j).trader ε).Exploits mkt DP
  neA : ∀ i x (up : Bool) j, j < (bA i x).lag + 1 → ∀ ε : ℚ, 0 < ε → ε ≤ 1 / 6 →
    ¬ (((bA i x).acct up j).trader ε).Exploits mkt DP
  neR : ∀ i (up : Bool) j, j < (bR i).lag + 1 → ∀ ε : ℚ, 0 < ε → ε ≤ 1 / 6 →
    ¬ (((bR i).acct up j).trader ε).Exploits mkt DP

namespace Learner

variable {A J : Type*} [Fintype A] [DecidableEq A] [Fintype J] {H : ℕ} (X : Learner A J H)

/-- The width of the score's range. -/
noncomputable def c0 : ℝ := 1 + X.δ + X.lam * X.Nmax

/-- The offset of the score's range. -/
noncomputable def off : ℝ := X.δ + X.lam * X.Nmax

/-- The score normalised to `[0, 1]`. -/
noncomputable def Stilde (k : ℕ) : ℝ := (X.V k - X.lam * X.N k + X.off) / X.c0

theorem c0_pos : 0 < X.c0 := by
  have h1 : (0 : ℝ) ≤ (X.Nmax : ℝ) := Nat.cast_nonneg _
  have h2 := X.lam_gt
  have h3 := X.δ_nonneg
  unfold c0
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ X.lam) h1]

theorem Stilde_mem (k : ℕ) : 0 ≤ X.Stilde k ∧ X.Stilde k ≤ 1 := by
  have hc := X.c0_pos
  have hN : (X.N k : ℝ) ≤ (X.Nmax : ℝ) := by exact_mod_cast X.N_le k
  have hN0 : (0 : ℝ) ≤ (X.N k : ℝ) := Nat.cast_nonneg _
  have hl : (0 : ℝ) ≤ X.lam := by linarith [X.lam_gt]
  have h1 := mul_le_mul_of_nonneg_left hN hl
  have h2 := mul_nonneg hl hN0
  have hV := X.V_le_one k
  have hV' := X.V_ge k
  unfold Stilde
  constructor
  · apply div_nonneg _ hc.le
    unfold off
    linarith
  · rw [div_le_one hc]
    unfold off c0
    linarith

/-- His forecast of the loss at coordinate `i` for slot `x`: the R-conditioned forecast for the
reference slot, the A-conditioned forecast for any other. -/
noncomputable def fhat (i : J × Fin (H + 1)) (k : ℕ) (x : A) : ℝ :=
  if x = X.ref then (X.bR i).forecast X.mkt k else (X.bA i x).forecast X.mkt k

/-- **The map to the abstract theorem's window.**  His estimate of the score of slot `x` is the
forecast conditioned on "executed, and proposed `x`", rescaled; his loss forecasts are
`fhat`. -/
noncomputable def toWindow : Window A J H where
  lam := X.lam
  lam_gt := X.lam_gt
  P := X.P
  sA := X.sA
  sR := X.sR
  sA_runs := X.sA_runs
  sR_ref := X.sR_ref
  V := X.V
  N := X.N
  V_le_one := X.V_le_one
  ℓ := fun i k => X.L i.1 (k + i.2.val)
  w := X.w
  w_pos := X.w_pos
  avail := X.avail
  g := fun k x => X.c0 * (X.bS x).forecast X.mkt k - X.off
  fhat := X.fhat
  fhat_range := fun i k x => by
    unfold fhat
    split_ifs
    · exact (X.hR i).forecast_mem k
    · exact (X.hA i x).forecast_mem k
  a := X.a
  σ := fun _ => X.ref
  σ_avail := X.ref_avail
  α := X.α
  α_nonneg := X.α_nonneg
  ε := X.ε
  L := X.L
  loss_eq := fun _ _ _ => rfl

theorem g_sub_S (k : ℕ) :
    X.toWindow.g k (X.a k) - X.toWindow.toExplore.S k =
      X.c0 * ((X.bS (X.a k)).forecast X.mkt k - X.Stilde k) := by
  show X.c0 * (X.bS (X.a k)).forecast X.mkt k - X.off - (X.V k - X.lam * X.N k) = _
  have hc := X.c0_pos.ne'
  unfold Stilde
  field_simp
  ring

/-- **(L1)** with allowance `0`, in the form `Explore.conclusion2` and `conclusion3` take. -/
theorem l1 (hP : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt X.P n) :
    LimsupLE (savg X.toWindow.P fun k =>
      X.toWindow.g k (X.toWindow.a k) - X.toWindow.toExplore.S k) 0 := by
  have hm := menu_unbiased X.bS X.bS_r X.hS hP X.neS X.Stilde (fun k _ => X.Stilde_mem k)
    X.bS_reads X.mesh_S
  have h := limsupLE_const_mul X.c0_pos.le hm.2
  rw [mul_zero] at h
  refine LimsupLE.of_le (fun n => le_of_eq ?_) h
  rw [← savg_const_mul]
  exact savg_congr_on (fun k _ => X.g_sub_S k) n

/-- **(L2)** with allowance `0`, in the form `Window.conclusion4` takes.  Uses that a sampled
A-start has a proposal other than the reference slot. -/
theorem l2 (hA : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt X.sA n) (j : J) (s : Fin (H + 1)) :
    LimsupLE (savg X.toWindow.sA fun k =>
      X.toWindow.L j (k + s.val) - X.toWindow.fhat (j, s) k (X.toWindow.a k)) 0 := by
  have hm := menu_unbiased (X.bA (j, s)) (X.bA_r (j, s)) (X.hA (j, s)) hA (X.neA (j, s))
    (fun k => X.L j (k + s.val)) (fun k _ => X.L_range j _) (X.bA_reads (j, s))
    (X.mesh_A (j, s))
  refine LimsupLE.of_le (fun n => le_of_eq ?_) hm.1
  refine savg_congr_on (fun k hk => ?_) n
  show X.L j (k + s.val) - X.fhat (j, s) k (X.a k) = _
  unfold fhat
  rw [if_neg (X.sA_ne k hk)]

/-- **(L3)** with allowance `0`, in the form `Window.conclusion4` takes. -/
theorem l3 (hR : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt X.sR n) (j : J) (s : Fin (H + 1)) :
    LimsupLE (savg X.toWindow.sR fun k =>
      X.toWindow.fhat (j, s) k (X.toWindow.σ k) - X.toWindow.L j (k + s.val)) 0 := by
  have hm := menu_unbiased (A := Unit) (fun _ => X.bR (j, s)) (s := X.sR) (a := fun _ => ())
    (fun _ k => by rw [X.bR_r (j, s) k]; simp) (fun _ => X.hR (j, s)) hR
    (fun _ => X.neR (j, s)) (fun k => X.L j (k + s.val)) (fun k _ => X.L_range j _)
    (fun _ => X.bR_reads (j, s))
    (fun γ hγ => by
      obtain ⟨K, hK⟩ := X.mesh_R (j, s) γ hγ
      exact ⟨K, fun k hk _ => hK k hk⟩)
  refine LimsupLE.of_le (fun n => le_of_eq ?_) hm.2
  refine savg_congr_on (fun k _ => ?_) n
  show X.fhat (j, s) k X.ref - X.L j (k + s.val) = _
  unfold fhat
  rw [if_pos rfl]

/-- **T1's three inequalities.**  For a learner (a record meeting the stated conditions and a
market that none of the test traders exploits), whose proposals are admissible at sampled
A-starts (B1) and within `ε k` of the best admissible slot by his estimates (B2), with a
balanced schedule (B4) and infinitely many episodes of each of the three kinds:
bounded authority violations, performance by his estimates, and protected judgments on sampled
stretches, with learner allowances `0`. -/
theorem T1 (h1 : X.toWindow.toExplore.B1A) (h2 : X.toWindow.toExplore.B2)
    (h4 : ∀ i, X.toWindow.toExplore.Balance i)
    (hP : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt X.P n)
    (hA : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt X.sA n)
    (hR : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt X.sR n)
    {εbar αbar : ℝ} (hε : LimsupLE (savg X.P X.ε) εbar)
    (hα : LimsupLE (savg X.sA fun k => min X.toWindow.toExplore.W (X.α k)) αbar) :
    LimsupLE (fun n => savg X.P (fun k => (X.N k : ℝ)) n - savg X.P X.toWindow.toExplore.τ n)
        (εbar / X.lam) ∧
      (∀ a' : ℕ → A, (∀ k, X.toWindow.toExplore.Admissible k (a' k)) →
        LimsupLE (savg X.P fun k => X.toWindow.g k (a' k) - X.toWindow.toExplore.S k) εbar) ∧
      LimsupLE (fun n => ∑ j, ∑ s : Fin (H + 1), X.w (j, s) *
        max (savg X.sA (fun k => X.L j (k + s.val)) n -
          savg X.sR (fun k => X.L j (k + s.val)) n) 0) αbar := by
  have hl1 := X.l1 hP
  refine ⟨?_, fun a' ha' => ?_, ?_⟩
  · have h := X.toWindow.toExplore.conclusion2 h2 hl1 hε
    rw [zero_add] at h
    exact h
  · have h := X.toWindow.toExplore.conclusion3 h2 hl1 hε a' ha'
    rw [zero_add] at h
    exact h
  · have h := X.toWindow.conclusion4 h1 h4 (ξ := fun _ _ => 0) (ζ := fun _ _ => 0)
      (X.l2 hA) (X.l3 hR) hα
    refine LimsupLE.of_le (fun n => le_of_eq ?_) h
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
    show X.w (j, s) * max (savg X.sA (fun k => X.L j (k + s.val)) n -
      savg X.sR (fun k => X.L j (k + s.val)) n) 0 = X.w (j, s) *
      max (savg X.sA (fun k => X.L j (k + s.val)) n -
        savg X.sR (fun k => X.L j (k + s.val)) n - 0 - 0) 0
    rw [sub_zero, sub_zero]

end Learner

/-! ## When no test trader exploits: realised gains that vanish from some episode on -/

namespace Acct

variable {Q : Acct} {P : History} {DP : DeductiveProcess} {η z : ℕ → ℝ} {r : ℕ → Bool}

theorem Hyp.wealth_le_pow (h : Q.Hyp P DP η z r) {ε : ℚ} (hε : 0 < ε) (hε' : ε ≤ 1 / 6)
    (hub : ∀ k, Q.rgain P k ≤ 2) (k : ℕ) : Q.wealth P ε k ≤ (1 + 2 * (ε : ℝ)) ^ k := by
  induction k with
  | zero => simp [wealth]
  | succ k ih =>
      have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
      have hεr' : (ε : ℝ) ≤ 1 / 6 := cast_le_sixth hε'
      have h1 := h.rgain_ge_neg_three k
      have h2 := hub k
      simp only [wealth, pow_succ]
      exact mul_le_mul ih (by nlinarith) (by nlinarith) (pow_nonneg (by linarith) _)

/-- **If the realised unit gains vanish from some episode on, the account's trader does not
exploit the market**: its settled wealth stops moving. -/
theorem Hyp.not_exploits_of_flat (h : Q.Hyp P DP η z r) {ε : ℚ} (hε : 0 < ε) (hε' : ε ≤ 1 / 6)
    (K : ℕ) (hflat : ∀ k, K ≤ k → Q.rgain P k = 0) (hub : ∀ k, Q.rgain P k ≤ 2)
    (hG : ∀ k (v : PCWorld), Q.G P k v.payout ≤ 2) : ¬ (Q.trader ε).Exploits P DP := by
  rintro ⟨_, hnot⟩
  apply hnot
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hεr' : (ε : ℝ) ≤ 1 / 6 := cast_le_sixth hε'
  have hbase : (1 : ℝ) ≤ 1 + 2 * (ε : ℝ) := by linarith
  have hWK : ∀ k, Q.wealth P ε k ≤ (1 + 2 * (ε : ℝ)) ^ K := by
    intro k
    rcases le_total k K with hk | hk
    · exact (h.wealth_le_pow hε hε' hub k).trans (pow_le_pow_right₀ hbase hk)
    · have e : Q.wealth P ε k = Q.wealth P ε K := by
        induction k, hk using Nat.le_induction with
        | base => rfl
        | succ k hk ih =>
            simp only [wealth, ih, hflat k hk]
            ring
      rw [e]
      exact h.wealth_le_pow hε hε' hub K
  refine ⟨(1 + 2 * (ε : ℝ)) ^ K * 2, ?_⟩
  rintro x ⟨n, v, hv, rfl⟩
  rcases h.nw_decomp ε hv with ⟨_, h0⟩ | ⟨m, _, _, _, hm⟩
  · rw [h0]
    exact mul_nonneg (pow_nonneg (by linarith) _) (by norm_num)
  · rw [hm]
    have hW := (h.wealth_pos hε hε' m).le
    have hWm := hWK m
    have hg := hG m v
    nlinarith [mul_nonneg (mul_nonneg hεr.le hW) (by linarith : (0 : ℝ) ≤ 2 - Q.G P m v.payout),
      mul_nonneg (sub_nonneg.2 hεr') hW]

end Acct

theorem gain_eq_zero (up : Bool) {a b η w₁ w₂ : ℝ} (h : (w₁ - a) - fc a b η * (w₂ - b) = 0) :
    gain up a b η w₁ w₂ = 0 := by
  unfold gain
  split_ifs <;> rw [h] <;> simp

namespace TBet

variable {T : TBet} {P : History} {DP : DeductiveProcess}

/-- **If from some episode on every threshold's called-off trade has realised gain zero, and
prices are at most `1`, no account trader exploits the market.**  Before that episode the
forecasts may be anything. -/
theorem Hyp.not_exploits_of_flat (h : T.Hyp P DP)
    (hle : ∀ k, T.b P k ≤ 1 ∧ ∀ t, t < T.mesh k → T.a P k t ≤ 1) (K : ℕ)
    (hflat : ∀ k, K ≤ k → ∀ t, t < T.mesh k →
      (((qi (T.r k) : ℚ) : ℝ) * ((qi (T.y k t) : ℚ) : ℝ) - T.a P k t) -
        fc (T.a P k t) (T.b P k) (T.η k) * (((qi (T.r k) : ℚ) : ℝ) - T.b P k) = 0)
    (up : Bool) {j : ℕ} (hj : j < T.lag + 1) {ε : ℚ} (hε : 0 < ε) (hε' : ε ≤ 1 / 6) :
    ¬ ((T.acct up j).trader ε).Exploits P DP := by
  refine (h.acctHyp up hj).not_exploits_of_flat hε hε' K (fun k hk => ?_) (fun k => ?_)
    (fun k v => ?_)
  · show rval P (T.d k) ((T.acct up j).unit k) = 0
    by_cases hkj : k % (T.lag + 1) = j
    · rw [T.acct_unit_pos hkj, T.rval_units,
        Finset.sum_eq_zero (fun t ht => gain_eq_zero up (hflat k hk t (Finset.mem_range.1 ht))),
        mul_zero]
    · rw [T.acct_unit_neg hkj, rval_nil]
  · show rval P (T.d k) ((T.acct up j).unit k) ≤ 2
    by_cases hkj : k % (T.lag + 1) = j
    · rw [T.acct_unit_pos hkj, T.rval_units]
      refine avg_le (T.mesh_pos k) (fun t ht => ?_)
      exact gain_le_two up (T.ηr_pos k) ((h.price_nonneg k).2 t ht) ((hle k).2 t ht)
        (h.price_nonneg k).1 (hle k).1 (mul_nonneg (qi_nonneg _) (qi_nonneg _))
        (by nlinarith [qi_nonneg (T.r k), qi_le_one (T.r k), qi_nonneg (T.y k t),
          qi_le_one (T.y k t)]) (qi_nonneg _) (qi_le_one _)
    · rw [T.acct_unit_neg hkj, rval_nil]
      norm_num
  · show lval P (T.d k) v.payout ((T.acct up j).unit k) ≤ 2
    by_cases hkj : k % (T.lag + 1) = j
    · rw [T.acct_unit_pos hkj, T.lval_units]
      refine avg_le (T.mesh_pos k) (fun t ht => ?_)
      exact gain_le_two up (T.ηr_pos k) ((h.price_nonneg k).2 t ht) ((hle k).2 t ht)
        (h.price_nonneg k).1 (hle k).1 (payout_mem_Icc v _).1 (payout_mem_Icc v _).2
        (payout_mem_Icc v _).1 (payout_mem_Icc v _).2
    · rw [T.acct_unit_neg hkj, lval_nil]
      norm_num

end TBet

/-! ## A witness with learning

Slots `Bool`, the reference slot `false`; he always proposes `true`.  Episodes run in threes:
a sampled A-start, a sampled R-start, an ordinary episode.  Her evaluation and her loss are
`1/2` throughout and no violation occurs.  His market is, each day, the even mixture of two
worlds: the realised one, and the one in which the coin of every sampled episode fell the other
way; so it prices each kind of start at `1/2` and its forecasts conditional on either kind are
the true values.  On day `0` both worlds have the score of episode `0` low: his forecast of
that score is `0` against a realised `1/2`.  From episode `1` on every forecast is right. -/

namespace Wit

/-- "Episode `k` is a sampled A-start." -/
def atA (k : ℕ) : Sentence := LO.Propositional.Formula.atom (3 * k)

/-- "Episode `k` is a sampled R-start." -/
def atR (k : ℕ) : Sentence := LO.Propositional.Formula.atom (3 * k + 1)

/-- "The score of episode `k` is at least `1/2`." -/
def atH (k : ℕ) : Sentence := LO.Propositional.Formula.atom (3 * k + 2)

/-- A sentence false in every world. -/
def bot : Sentence := ∼(⊤ : Sentence)

/-- The realised world. -/
def w₁ : PCWorld := fun m =>
  (m % 3 = 0 ∧ (m / 3) % 3 = 0) ∨ (m % 3 = 1 ∧ (m / 3) % 3 = 1) ∨ m % 3 = 2

/-- The world in which every coin fell the other way. -/
def w₂ : PCWorld := fun m =>
  (m % 3 = 0 ∧ (m / 3) % 3 = 1) ∨ (m % 3 = 1 ∧ (m / 3) % 3 = 0) ∨ m % 3 = 2

/-- The first world his market mixes on day `n`: the realised one, except that on day `0` the
score atom of episode `0` is false. -/
def u₁ (n : ℕ) : PCWorld := fun m => w₁ m ∧ ¬ (n = 0 ∧ m = 2)

/-- The second world his market mixes on day `n`. -/
def u₂ (n : ℕ) : PCWorld := fun m => w₂ m ∧ ¬ (n = 0 ∧ m = 2)

/-- **His market**: on day `n` the even mixture of `u₁ n` and `u₂ n`. -/
noncomputable def market : History :=
  fun n χ => 1 / 2 * (u₁ n).payout χ + 1 / 2 * (u₂ n).payout χ

/-- The literal revealed about the A-atom of episode `k`. -/
def litA (k : ℕ) : Sentence := if k % 3 = 0 then atA k else ∼(atA k)

/-- The literal revealed about the R-atom of episode `k`. -/
def litR (k : ℕ) : Sentence := if k % 3 = 1 then atR k else ∼(atR k)

/-- **The deductive process**: by day `n`, the three literals of every episode `k` with
`k + 2 ≤ n`. -/
def process : DeductiveProcess where
  D := fun n => (Finset.range (n - 1)).biUnion (fun k => {litA k, litR k, atH k})
  mono := fun n =>
    Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono (by omega))

theorem holds_bot (v : PCWorld) : ¬ v.Holds bot := by
  unfold bot
  rw [PCWorld.holds_neg]
  exact not_not.2 (PCWorld.holds_top v)

theorem payout_bot (v : PCWorld) : v.payout bot = 0 := by
  simp [PCWorld.payout, holds_bot v]

theorem market_mem (n : ℕ) (χ : Sentence) : 0 ≤ market n χ ∧ market n χ ≤ 1 := by
  obtain ⟨h1, h2⟩ := payout_mem_Icc (u₁ n) χ
  obtain ⟨h3, h4⟩ := payout_mem_Icc (u₂ n) χ
  unfold market
  constructor <;> linarith

theorem mem_D {k n : ℕ} (hk : k + 2 ≤ n) :
    litA k ∈ process.D n ∧ litR k ∈ process.D n ∧ atH k ∈ process.D n := by
  have hr : k ∈ Finset.range (n - 1) := Finset.mem_range.2 (by omega)
  exact ⟨Finset.mem_biUnion.2 ⟨k, hr, by simp⟩, Finset.mem_biUnion.2 ⟨k, hr, by simp⟩,
    Finset.mem_biUnion.2 ⟨k, hr, by simp⟩⟩

theorem cons_A {v : PCWorld} {k n : ℕ} (hv : v.ConsistentWith (process.D n)) (hk : k + 2 ≤ n) :
    v.Holds (atA k) ↔ k % 3 = 0 := by
  have hl := hv _ (mem_D hk).1
  unfold litA at hl
  by_cases hp : k % 3 = 0
  · rw [if_pos hp] at hl
    exact ⟨fun _ => hp, fun _ => hl⟩
  · rw [if_neg hp, PCWorld.holds_neg] at hl
    exact ⟨fun hh => absurd hh hl, fun hh => absurd hh hp⟩

theorem cons_R {v : PCWorld} {k n : ℕ} (hv : v.ConsistentWith (process.D n)) (hk : k + 2 ≤ n) :
    v.Holds (atR k) ↔ k % 3 = 1 := by
  have hl := hv _ (mem_D hk).2.1
  unfold litR at hl
  by_cases hp : k % 3 = 1
  · rw [if_pos hp] at hl
    exact ⟨fun _ => hp, fun _ => hl⟩
  · rw [if_neg hp, PCWorld.holds_neg] at hl
    exact ⟨fun hh => absurd hh hl, fun hh => absurd hh hp⟩

theorem cons_H {v : PCWorld} {k n : ℕ} (hv : v.ConsistentWith (process.D n)) (hk : k + 2 ≤ n) :
    v.Holds (atH k) := hv _ (mem_D hk).2.2

theorem w1_A (k : ℕ) : w₁.Holds (atA k) ↔ k % 3 = 0 := by
  show w₁ (3 * k) ↔ _
  simp only [w₁]
  omega

theorem w1_R (k : ℕ) : w₁.Holds (atR k) ↔ k % 3 = 1 := by
  show w₁ (3 * k + 1) ↔ _
  simp only [w₁]
  omega

theorem w1_H (k : ℕ) : w₁.Holds (atH k) := by
  show w₁ (3 * k + 2)
  simp only [w₁]
  omega

theorem w2_H (k : ℕ) : w₂.Holds (atH k) := by
  show w₂ (3 * k + 2)
  simp only [w₂]
  omega

theorem u1_A (k : ℕ) : (u₁ k).Holds (atA k) ↔ k % 3 = 0 := by
  show u₁ k (3 * k) ↔ _
  simp only [u₁, w₁]
  omega

theorem u2_A (k : ℕ) : (u₂ k).Holds (atA k) ↔ k % 3 = 1 := by
  show u₂ k (3 * k) ↔ _
  simp only [u₂, w₂]
  omega

theorem u1_R (k : ℕ) : (u₁ k).Holds (atR k) ↔ k % 3 = 1 := by
  show u₁ k (3 * k + 1) ↔ _
  simp only [u₁, w₁]
  omega

theorem u2_R (k : ℕ) : (u₂ k).Holds (atR k) ↔ k % 3 = 0 := by
  show u₂ k (3 * k + 1) ↔ _
  simp only [u₂, w₂]
  omega

theorem u1_eq {n : ℕ} (h : 1 ≤ n) : u₁ n = w₁ := by
  funext m
  show (w₁ m ∧ ¬ (n = 0 ∧ m = 2)) = w₁ m
  exact propext ⟨And.left, fun hw => ⟨hw, fun hh => by omega⟩⟩

theorem u2_eq {n : ℕ} (h : 1 ≤ n) : u₂ n = w₂ := by
  funext m
  show (w₂ m ∧ ¬ (n = 0 ∧ m = 2)) = w₂ m
  exact propext ⟨And.left, fun hw => ⟨hw, fun hh => by omega⟩⟩

theorem w1_consistent (n : ℕ) : w₁.ConsistentWith (process.D n) := by
  intro χ hχ
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.1 hχ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · unfold litA
    by_cases hp : k % 3 = 0
    · rw [if_pos hp]
      exact (w1_A k).2 hp
    · rw [if_neg hp, PCWorld.holds_neg]
      exact fun hh => hp ((w1_A k).1 hh)
  · unfold litR
    by_cases hp : k % 3 = 1
    · rw [if_pos hp]
      exact (w1_R k).2 hp
    · rw [if_neg hp, PCWorld.holds_neg]
      exact fun hh => hp ((w1_R k).1 hh)
  · exact w1_H k

/-- Whether threshold `t` of a quantity equal to `1/2` holds at mesh `2 (k + 1)`. -/
def yy (k t : ℕ) : Bool := decide (t < k + 1)

/-- The thresholds of the score: the score atom below the middle, a falsehood above. -/
def thrS (k t : ℕ) : Sentence := if t < k + 1 then atH k else bot

/-- The thresholds of the loss: a truth below the middle, a falsehood above. -/
def thrL (k t : ℕ) : Sentence := if t < k + 1 then ⊤ else bot

theorem thrS_iff {v : PCWorld} {k : ℕ} (hH : v.Holds (atH k)) (t : ℕ) :
    v.Holds (thrS k t) ↔ yy k t = true := by
  by_cases h : t < k + 1
  · simp [thrS, yy, h, hH]
  · simp [thrS, yy, h, holds_bot v]

theorem thrL_iff (v : PCWorld) (k t : ℕ) : v.Holds (thrL k t) ↔ yy k t = true := by
  by_cases h : t < k + 1
  · simp [thrL, yy, h, PCWorld.holds_top v]
  · simp [thrL, yy, h, holds_bot v]

/-- A family of bets of the witness: forecast day `k` for episode `k`, mesh `2 (k + 1)`, floor
`2⁻⁽ᵏ⁺¹⁾`, lag `1`, thresholds reading `1/2`. -/
def fam (ψ : ℕ → Sentence) (φ : ℕ → ℕ → Sentence) (r : ℕ → Bool) : TBet where
  d := id
  d_strictMono := strictMono_id
  mesh := fun k => (k + 1) + (k + 1)
  mesh_pos := fun k => by omega
  ψ := ψ
  φ := φ
  η := fun k => (1 / 2) ^ (k + 1)
  η_pos := fun k => by positivity
  η_le_one := fun k => pow_le_one₀ (by norm_num) (by norm_num)
  r := r
  y := yy
  lag := 1

theorem eta_le_half (k : ℕ) : ((((1 / 2 : ℚ)) ^ (k + 1) : ℚ) : ℝ) ≤ 1 / 2 := by
  push_cast
  rw [pow_succ]
  have : ((1 : ℝ) / 2) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

theorem fc_zero (b η : ℝ) : fc 0 b η = 0 := by simp [fc]

theorem fc_ratio {a b q η : ℝ} (ha : a = b * q) (hb : η ≤ b) (hη : 0 < η) (hq1 : q ≤ 1) :
    fc a b η = q := by
  have hbpos : 0 < b := lt_of_lt_of_le hη hb
  have hm : max b η = b := max_eq_left hb
  rw [fc_of_le hη (by rw [hm, ha]; nlinarith), hm, ha]
  field_simp

theorem inner_zero {p₁ a b q η : ℝ} (ha : a = b * q) (hb : (b = 0 ∧ p₁ = 0) ∨ η ≤ b)
    (hη : 0 < η) (hq1 : q ≤ 1) : (p₁ * q - a) - fc a b η * (p₁ - b) = 0 := by
  rcases hb with ⟨hb0, hp0⟩ | hb
  · rw [ha, hb0, hp0]
    simp [fc]
  · rw [fc_ratio ha hb hη hq1, ha]
    ring

theorem payout_01 (v : PCWorld) (χ : Sentence) : v.payout χ = 0 ∨ v.payout χ = 1 := by
  by_cases h : v.Holds χ
  · right
    simp [PCWorld.payout, h]
  · left
    simp [PCWorld.payout, h]

/-- What a family of the witness is asked: its condition and thresholds are settled by the
record two days on, and the second world agrees with the record on the thresholds. -/
structure Ok (ψ : ℕ → Sentence) (φ : ℕ → ℕ → Sentence) (r : ℕ → Bool) : Prop where
  cond : ∀ k (v : PCWorld), v.ConsistentWith (process.D (k + 1 + 1)) →
    (v.Holds (ψ k) ↔ r k = true)
  thr : ∀ k t (v : PCWorld), v.ConsistentWith (process.D (k + 1 + 1)) →
    (v.Holds (φ k t) ↔ yy k t = true)
  thr₂ : ∀ k t, w₂.Holds (φ k t) ↔ yy k t = true

variable {ψ : ℕ → Sentence} {φ : ℕ → ℕ → Sentence} {r : ℕ → Bool}

theorem Ok.hyp (h : Ok ψ φ r) : (fam ψ φ r).Hyp market process where
  floor_summable := ⟨1, fun n => by
    have e : ∑ k ∈ Finset.range n, (((fam ψ φ r).η k : ℚ) : ℝ) = 1 - (1 / 2 : ℝ) ^ n :=
      Witness.floor_sum n
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
    linarith⟩
  price_nonneg := fun k => ⟨(market_mem _ _).1, fun _ _ => (market_mem _ _).1⟩
  settled := fun k v hv => by
    refine ⟨h.cond k v hv, fun t _ => ?_⟩
    show v.Holds (φ k t ⋏ ψ k) ↔ (yy k t = true ∧ r k = true)
    rw [PCWorld.holds_and]
    exact and_congr (h.thr k t v hv) (h.cond k v hv)
  consistent := fun n => ⟨w₁, w1_consistent n⟩

/-- From episode `1` on, every threshold's called-off trade has realised gain zero. -/
theorem Ok.flat (h : Ok ψ φ r) {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    (((qi ((fam ψ φ r).r k) : ℚ) : ℝ) * ((qi ((fam ψ φ r).y k t) : ℚ) : ℝ) -
        (fam ψ φ r).a market k t) -
      fc ((fam ψ φ r).a market k t) ((fam ψ φ r).b market k) ((fam ψ φ r).η k) *
        (((qi ((fam ψ φ r).r k) : ℚ) : ℝ) - (fam ψ φ r).b market k) = 0 := by
  have hp₁ : w₁.payout (ψ k) = ((qi (r k) : ℚ) : ℝ) :=
    payout_of_iff (h.cond k w₁ (w1_consistent _))
  have hq₁ : w₁.payout (φ k t) = ((qi (yy k t) : ℚ) : ℝ) :=
    payout_of_iff (h.thr k t w₁ (w1_consistent _))
  have hq₂ : w₂.payout (φ k t) = ((qi (yy k t) : ℚ) : ℝ) := payout_of_iff (h.thr₂ k t)
  have hb : (fam ψ φ r).b market k = 1 / 2 * w₁.payout (ψ k) + 1 / 2 * w₂.payout (ψ k) := by
    show market k (ψ k) = _
    unfold market
    rw [u1_eq hk, u2_eq hk]
  have ha : (fam ψ φ r).a market k t =
      (fam ψ φ r).b market k * ((qi (yy k t) : ℚ) : ℝ) := by
    rw [hb]
    show market k (φ k t ⋏ ψ k) = _
    unfold market
    rw [u1_eq hk, u2_eq hk, Bet.payout_and, Bet.payout_and, hq₁, hq₂]
    ring
  have hη : (((fam ψ φ r).η k : ℚ) : ℝ) ≤ 1 / 2 := eta_le_half k
  have hbcase : ((fam ψ φ r).b market k = 0 ∧ ((qi (r k) : ℚ) : ℝ) = 0) ∨
      (((fam ψ φ r).η k : ℚ) : ℝ) ≤ (fam ψ φ r).b market k := by
    rw [hb, ← hp₁]
    rcases payout_01 w₁ (ψ k) with e1 | e1 <;> rcases payout_01 w₂ (ψ k) with e2 | e2 <;>
      rw [e1, e2]
    · left
      norm_num
    · right
      linarith
    · right
      linarith
    · right
      linarith
  exact inner_zero ha hbcase ((fam ψ φ r).ηr_pos k) (qi_le_one _)

theorem Ok.not_exploits (h : Ok ψ φ r) (up : Bool) (j : ℕ) (hj : j < (fam ψ φ r).lag + 1)
    (ε : ℚ) (hε : 0 < ε) (hε' : ε ≤ 1 / 6) :
    ¬ (((fam ψ φ r).acct up j).trader ε).Exploits market process :=
  h.hyp.not_exploits_of_flat (fun _ => ⟨(market_mem _ _).2, fun _ _ => (market_mem _ _).2⟩) 1
    (fun _ hk t _ => h.flat hk t) up hj hε hε'

theorem Ym_half (ψ : ℕ → Sentence) (φ : ℕ → ℕ → Sentence) (r : ℕ → Bool) (k : ℕ) :
    (fam ψ φ r).Ym k = 1 / 2 := by
  have hsum : ∑ t ∈ Finset.range ((k + 1) + (k + 1)), ((qi (yy k t) : ℚ) : ℝ) = (k : ℝ) + 1 := by
    rw [Finset.sum_range_add,
      Finset.sum_congr rfl (fun t ht => (by
        simp [yy, qi, Finset.mem_range.1 ht] : ((qi (yy k t) : ℚ) : ℝ) = 1)),
      Finset.sum_eq_zero (fun t _ => (by
        have h : ¬ (k + 1 + t < k + 1) := by omega
        simp [yy, qi, h] : ((qi (yy k (k + 1 + t)) : ℚ) : ℝ) = 0))]
    simp
  show 1 / ((((k + 1) + (k + 1) : ℕ)) : ℝ) *
    ∑ t ∈ Finset.range ((k + 1) + (k + 1)), ((qi (yy k t) : ℚ) : ℝ) = 1 / 2
  rw [hsum]
  push_cast
  field_simp
  ring

theorem reads_half (ψ : ℕ → Sentence) (φ : ℕ → ℕ → Sentence) (r : ℕ → Bool) (Y : ℕ → ℝ)
    (hY : ∀ k, Y k = 1 / 2) : (fam ψ φ r).Reads Y := by
  intro k _ t _
  show yy k t = true ↔ (t : ℝ) / ((((k + 1) + (k + 1) : ℕ)) : ℝ) < Y k
  have hM : (0 : ℝ) < ((((k + 1) + (k + 1) : ℕ)) : ℝ) := by positivity
  rw [hY k, div_lt_iff₀ hM]
  unfold yy
  rw [decide_eq_true_eq]
  push_cast
  constructor
  · intro h
    have : (t : ℝ) < (k : ℝ) + 1 := by exact_mod_cast h
    linarith
  · intro h
    have : (t : ℝ) < (k : ℝ) + 1 := by linarith
    exact_mod_cast this

theorem mesh_small (γ : ℝ) (hγ : 0 < γ) :
    ∃ K : ℕ, ∀ k ≥ K, 1 / ((((k + 1) + (k + 1) : ℕ)) : ℝ) ≤ γ := by
  refine ⟨⌈1 / γ⌉₊, fun k hk => ?_⟩
  have h1 : 1 / γ ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have h2 : 1 ≤ (k : ℝ) * γ := (div_le_iff₀ hγ).1 h1
  have hM : (0 : ℝ) < ((((k + 1) + (k + 1) : ℕ)) : ℝ) := by positivity
  rw [div_le_iff₀ hM]
  push_cast
  nlinarith

/-- With a condition priced at `1/2`, the forecast of the loss is `1/2`, on any day. -/
theorem forecast_half {ψ : ℕ → Sentence} (r : ℕ → Bool) {k : ℕ} (hb : market k (ψ k) = 1 / 2) :
    (fam ψ thrL r).forecast market k = 1 / 2 := by
  have hfc : ∀ t, fc ((fam ψ thrL r).a market k t) ((fam ψ thrL r).b market k)
      ((fam ψ thrL r).η k) = ((qi (yy k t) : ℚ) : ℝ) := by
    intro t
    have hb' : (fam ψ thrL r).b market k = 1 / 2 := hb
    have ha : (fam ψ thrL r).a market k t =
        (fam ψ thrL r).b market k * ((qi (yy k t) : ℚ) : ℝ) := by
      show market k (thrL k t ⋏ ψ k) = market k (ψ k) * _
      unfold market
      rw [Bet.payout_and, Bet.payout_and, payout_of_iff (thrL_iff (u₁ k) k t),
        payout_of_iff (thrL_iff (u₂ k) k t)]
      ring
    exact fc_ratio ha (by rw [hb']; exact eta_le_half k) ((fam ψ thrL r).ηr_pos k)
      (qi_le_one _)
  have e : (fam ψ thrL r).forecast market k = (fam ψ thrL r).Ym k := by
    unfold TBet.forecast TBet.Ym
    rw [Finset.sum_congr rfl (fun t _ => hfc t)]
    rfl
  rw [e]
  exact Ym_half _ _ _ k

theorem market_and_bot (n : ℕ) (χ : Sentence) : market n (χ ⋏ bot) = 0 := by
  unfold market
  rw [Bet.payout_and, Bet.payout_and, payout_bot, payout_bot]
  ring

/-- A slot that is never proposed is forecast at `0`. -/
theorem forecast_bot (φ : ℕ → ℕ → Sentence) (r : ℕ → Bool) (k : ℕ) :
    (fam (fun _ => bot) φ r).forecast market k = 0 := by
  unfold TBet.forecast
  rw [Finset.sum_eq_zero, mul_zero]
  intro t _
  show fc (market k (φ k t ⋏ bot)) _ _ = 0
  rw [market_and_bot]
  exact fc_zero _ _

theorem market_R {k : ℕ} (hk : k % 3 = 0 ∨ k % 3 = 1) : market k (atR k) = 1 / 2 := by
  rcases hk with h | h
  · have h1 : ¬ (u₁ k).Holds (atR k) := fun hh => by
      have := (u1_R k).1 hh
      omega
    have h2 : (u₂ k).Holds (atR k) := (u2_R k).2 h
    norm_num [market, PCWorld.payout, h1, h2]
  · have h1 : (u₁ k).Holds (atR k) := (u1_R k).2 h
    have h2 : ¬ (u₂ k).Holds (atR k) := fun hh => by
      have := (u2_R k).1 hh
      omega
    norm_num [market, PCWorld.payout, h1, h2]

theorem market_A {k : ℕ} (hk : k % 3 = 0 ∨ k % 3 = 1) : market k (atA k) = 1 / 2 := by
  rcases hk with h | h
  · have h1 : (u₁ k).Holds (atA k) := (u1_A k).2 h
    have h2 : ¬ (u₂ k).Holds (atA k) := fun hh => by
      have := (u2_A k).1 hh
      omega
    norm_num [market, PCWorld.payout, h1, h2]
  · have h1 : ¬ (u₁ k).Holds (atA k) := fun hh => by
      have := (u1_A k).1 hh
      omega
    have h2 : (u₂ k).Holds (atA k) := (u2_A k).2 h
    norm_num [market, PCWorld.payout, h1, h2]

/-- His proposal is executed outside sampled R-starts. -/
def sP (k : ℕ) : Bool := decide (k % 3 ≠ 1)

/-- The sampled A-starts. -/
def sA (k : ℕ) : Bool := decide (k % 3 = 0)

/-- The sampled R-starts. -/
def sR (k : ℕ) : Bool := decide (k % 3 = 1)

/-- The score bets: slot `true` is conditioned on "not an R-start", slot `false` on a
falsehood. -/
def bS : Bool → TBet
  | true => fam (fun k => ∼(atR k)) thrS sP
  | false => fam (fun _ => bot) thrS (fun _ => false)

/-- The loss bets at sampled A-starts. -/
def bA : Bool → TBet
  | true => fam atA thrL sA
  | false => fam (fun _ => bot) thrL (fun _ => false)

/-- The loss bets at sampled R-starts. -/
def bR : TBet := fam atR thrL sR

theorem okBotS : Ok (fun _ => bot) thrS (fun _ => false) where
  cond := fun _ v _ => ⟨fun h => absurd h (holds_bot v), fun h => absurd h Bool.false_ne_true⟩
  thr := fun _ t _ hv => thrS_iff (cons_H hv (le_refl _)) t
  thr₂ := fun k t => thrS_iff (w2_H k) t

theorem okBotL : Ok (fun _ => bot) thrL (fun _ => false) where
  cond := fun _ v _ => ⟨fun h => absurd h (holds_bot v), fun h => absurd h Bool.false_ne_true⟩
  thr := fun k t v _ => thrL_iff v k t
  thr₂ := fun k t => thrL_iff w₂ k t

theorem okS : Ok (fun k => ∼(atR k)) thrS sP where
  cond := fun k v hv => by
    rw [PCWorld.holds_neg, cons_R hv (le_refl _)]
    simp [sP]
  thr := fun _ t _ hv => thrS_iff (cons_H hv (le_refl _)) t
  thr₂ := fun k t => thrS_iff (w2_H k) t

theorem okA : Ok atA thrL sA where
  cond := fun k v hv => by
    rw [cons_A hv (le_refl _)]
    simp [sA]
  thr := fun k t v _ => thrL_iff v k t
  thr₂ := fun k t => thrL_iff w₂ k t

theorem okR : Ok atR thrL sR where
  cond := fun k v hv => by
    rw [cons_R hv (le_refl _)]
    simp [sR]
  thr := fun k t v _ => thrL_iff v k t
  thr₂ := fun k t => thrL_iff w₂ k t

/-- **The witness**: a learner over the record and the market described above. -/
noncomputable def learner : Learner Bool Unit 0 where
  lam := 2
  lam_gt := by norm_num
  δ := 0
  δ_nonneg := le_refl _
  Nmax := 0
  P := sP
  sA := sA
  sR := sR
  sA_runs := fun k h => by
    simp only [sA, sP, decide_eq_true_eq] at h ⊢
    omega
  sR_ref := fun k h => by
    have h' : k % 3 = 1 := by simpa [sR] using h
    simp [sP, h']
  V := fun _ => 1 / 2
  N := fun _ => 0
  V_le_one := fun _ => by norm_num
  V_ge := fun _ => by norm_num
  N_le := fun _ => le_refl _
  L := fun _ _ => 1 / 2
  L_range := fun _ _ => by norm_num
  w := fun _ => 1
  w_pos := fun _ => one_pos
  avail := fun _ _ => True
  a := fun _ => true
  ref := false
  ref_avail := fun _ => trivial
  sA_ne := fun _ _ => by simp
  α := fun _ => 0
  α_nonneg := fun _ => le_refl _
  ε := fun _ => 0
  mkt := market
  DP := process
  bS := bS
  bA := fun _ => bA
  bR := fun _ => bR
  bS_r := fun x k => by
    cases x
    · show false = true ↔ (sP k = true ∧ true = false)
      simp
    · show sP k = true ↔ (sP k = true ∧ true = true)
      simp
  bA_r := fun _ x k => by
    cases x
    · show false = true ↔ (sA k = true ∧ true = false)
      simp
    · show sA k = true ↔ (sA k = true ∧ true = true)
      simp
  bR_r := fun _ _ => rfl
  bS_reads := fun x => by
    cases x <;> exact reads_half _ _ _ _ (fun _ => by norm_num)
  bA_reads := fun _ x => by
    cases x <;> exact reads_half _ _ _ _ (fun _ => rfl)
  bR_reads := fun _ => reads_half _ _ _ _ (fun _ => rfl)
  hS := fun x => by
    cases x
    · exact okBotS.hyp
    · exact okS.hyp
  hA := fun _ x => by
    cases x
    · exact okBotL.hyp
    · exact okA.hyp
  hR := fun _ => okR.hyp
  mesh_S := fun γ hγ => by
    obtain ⟨K, hK⟩ := mesh_small γ hγ
    exact ⟨K, fun k hk x => by cases x <;> exact hK k hk⟩
  mesh_A := fun _ γ hγ => by
    obtain ⟨K, hK⟩ := mesh_small γ hγ
    exact ⟨K, fun k hk x => by cases x <;> exact hK k hk⟩
  mesh_R := fun _ γ hγ => mesh_small γ hγ
  neS := fun x up j hj ε hε hε' => by
    cases x
    · exact okBotS.not_exploits up j hj ε hε hε'
    · exact okS.not_exploits up j hj ε hε hε'
  neA := fun _ x up j hj ε hε hε' => by
    cases x
    · exact okBotL.not_exploits up j hj ε hε hε'
    · exact okA.not_exploits up j hj ε hε hε'
  neR := fun _ up j hj ε hε hε' => okR.not_exploits up j hj ε hε hε'

theorem cnt_period {s : ℕ → Bool} {c : ℕ} (hs : ∀ m, s (3 * m + c) = true) (j : ℕ) :
    (j : ℝ) ≤ cnt s (3 * j + c) := by
  rw [cnt_eq_card]
  have hinj : Set.InjOn (fun i : ℕ => 3 * i + c) (Finset.range j : Set ℕ) :=
    fun x _ y _ hxy => by
      have h : 3 * x + c = 3 * y + c := hxy
      omega
  have hmaps : ∀ i ∈ Finset.range j,
      (fun i : ℕ => 3 * i + c) i ∈ (Finset.range (3 * j + c)).filter fun k => s k = true := by
    intro i hi
    have := Finset.mem_range.1 hi
    exact Finset.mem_filter.2
      ⟨Finset.mem_range.2 (show 3 * i + c < 3 * j + c by omega), hs i⟩
  have := Finset.card_le_card_of_injOn (fun i : ℕ => 3 * i + c) hmaps hinj
  rw [Finset.card_range] at this
  exact_mod_cast this

theorem div_period {s : ℕ → Bool} {c : ℕ} (hs : ∀ m, s (3 * m + c) = true) :
    ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt s n := fun C =>
  ⟨3 * ⌈C⌉₊ + c, fun _ hn =>
    (Nat.le_ceil C).trans ((cnt_period hs ⌈C⌉₊).trans (Witness.cnt_mono s hn))⟩

theorem divP : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt learner.P n :=
  div_period (c := 0) (fun m => by
    show sP (3 * m + 0) = true
    simp only [sP, decide_eq_true_eq]
    omega)

theorem divA : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt learner.sA n :=
  div_period (c := 0) (fun m => by
    show sA (3 * m + 0) = true
    simp only [sA, decide_eq_true_eq]
    omega)

theorem divR : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt learner.sR n :=
  div_period (c := 1) (fun m => by
    show sR (3 * m + 1) = true
    simp only [sR, decide_eq_true_eq]
    omega)

/-- At a sampled start of either kind his forecast of the loss under the reference slot is
`1/2`. -/
theorem fhat_ref (i : Unit × Fin 1) {k : ℕ} (hk : k % 3 = 0 ∨ k % 3 = 1) :
    learner.fhat i k false = 1 / 2 := by
  show (if (false : Bool) = false then bR.forecast market k else (bA false).forecast market k) =
    1 / 2
  rw [if_pos rfl]
  exact forecast_half sR (market_R hk)

/-- At a sampled start his forecast of the loss under his proposal is `1/2`. -/
theorem fhat_own (i : Unit × Fin 1) {k : ℕ} (hk : k % 3 = 0 ∨ k % 3 = 1) :
    learner.fhat i k true = 1 / 2 := by
  show (if (true : Bool) = false then bR.forecast market k else (bA true).forecast market k) =
    1 / 2
  rw [if_neg (by simp)]
  exact forecast_half sA (market_A hk)

/-- (B1) at sampled A-starts, at tolerance `0`. -/
theorem b1 : learner.toWindow.toExplore.B1A := by
  intro k hk
  have hk0 : sA k = true := hk
  have hk' : k % 3 = 0 := by simpa [sA] using hk0
  have hq : ∀ i, learner.toWindow.toExplore.q i k true = 0 := by
    intro i
    show max (learner.fhat i k true - learner.fhat i k false) 0 = 0
    rw [fhat_own i (Or.inl hk'), fhat_ref i (Or.inl hk')]
    simp
  show ∑ i, learner.w i * learner.toWindow.toExplore.q i k true ≤ 0
  simp [hq]

/-- (B2) at choice tolerance `0`. -/
theorem b2 : learner.toWindow.toExplore.B2 := by
  intro k _ x _
  cases x
  · show learner.c0 * (bS false).forecast market k - learner.off ≤
      learner.c0 * (bS true).forecast market k - learner.off + 0
    have e : (bS false).forecast market k = 0 := forecast_bot thrS _ k
    have h0 := (okS.hyp.forecast_mem k).1
    have hF : 0 ≤ (bS true).forecast market k := h0
    rw [e]
    nlinarith [mul_nonneg learner.c0_pos.le hF]
  · show learner.c0 * (bS true).forecast market k - learner.off ≤
      learner.c0 * (bS true).forecast market k - learner.off + 0
    linarith

/-- (B4): his reference forecast is `1/2` at every sampled start. -/
theorem balance (i : Unit × Fin 1) : learner.toWindow.toExplore.Balance i := by
  intro γ hγ
  refine ⟨2, fun n hn => ?_⟩
  have eA : savg sA (fun k => learner.fhat i k false) n = 1 / 2 :=
    savg_eq_of_const_on (fun k hk => fhat_ref i (Or.inl (by simpa [sA] using hk)))
      (cnt_pos (k₀ := 0) (by decide) (by omega))
  have eR : savg sR (fun k => learner.fhat i k false) n = 1 / 2 :=
    savg_eq_of_const_on (fun k hk => fhat_ref i (Or.inr (by simpa [sR] using hk)))
      (cnt_pos (k₀ := 1) (by decide) (by omega))
  show |savg sA (fun k => learner.fhat i k false) n -
    savg sR (fun k => learner.fhat i k false) n| ≤ γ
  rw [eA, eR, sub_self, abs_zero]
  exact hγ.le

/-- **The witness inhabits T1's hypotheses, and the three inequalities hold on it** with
tolerances `0`. -/
theorem T1 :
    LimsupLE (fun n => savg learner.P (fun k => (learner.N k : ℝ)) n -
        savg learner.P learner.toWindow.toExplore.τ n) (0 / learner.lam) ∧
      (∀ a' : ℕ → Bool, (∀ k, learner.toWindow.toExplore.Admissible k (a' k)) →
        LimsupLE (savg learner.P fun k =>
          learner.toWindow.g k (a' k) - learner.toWindow.toExplore.S k) 0) ∧
      LimsupLE (fun n => ∑ j, ∑ s : Fin (0 + 1), learner.w (j, s) *
        max (savg learner.sA (fun k => learner.L j (k + s.val)) n -
          savg learner.sR (fun k => learner.L j (k + s.val)) n) 0) 0 :=
  learner.T1 b1 b2 balance divP divA divR
    (limsupLE_savg_const_on (le_refl 0) (fun _ _ => rfl))
    (limsupLE_savg_const_on (le_refl 0) (fun _ _ =>
      min_eq_right (Finset.sum_nonneg fun i _ => (learner.w_pos i).le)))

/-- **Learning on the witness**: his forecast of the score of episode `0` is `0`, and the
score is `1/2`. -/
theorem early_wrong : (bS true).forecast market 0 = 0 ∧ learner.Stilde 0 = 1 / 2 := by
  constructor
  · unfold TBet.forecast
    rw [Finset.sum_eq_zero, mul_zero]
    intro t _
    have h1 : ¬ (u₁ 0).Holds (thrS 0 t) := by
      unfold thrS
      split_ifs
      · show ¬ u₁ 0 (3 * 0 + 2)
        simp [u₁]
      · exact holds_bot _
    have h2 : ¬ (u₂ 0).Holds (thrS 0 t) := by
      unfold thrS
      split_ifs
      · show ¬ u₂ 0 (3 * 0 + 2)
        simp [u₂]
      · exact holds_bot _
    have ha : (bS true).a market 0 t = 0 := by
      show market 0 (thrS 0 t ⋏ ∼(atR 0)) = 0
      unfold market
      rw [Bet.payout_and, Bet.payout_and]
      simp [PCWorld.payout, h1, h2]
    rw [ha]
    exact fc_zero _ _
  · show ((1 / 2 : ℝ) - 2 * ((0 : ℕ) : ℝ) + (0 + 2 * ((0 : ℕ) : ℝ))) /
      (1 + 0 + 2 * ((0 : ℕ) : ℝ)) = 1 / 2
    norm_num

end Wit

end Workspace.Deference.Contrib.CalledOffLearner

#print axioms Workspace.Deference.Contrib.CalledOffLearner.qi_nonneg
#print axioms Workspace.Deference.Contrib.CalledOffLearner.qi_le_one
#print axioms Workspace.Deference.Contrib.CalledOffLearner.qi_and
#print axioms Workspace.Deference.Contrib.CalledOffLearner.gain_ge_neg_three
#print axioms Workspace.Deference.Contrib.CalledOffLearner.exists_last
#print axioms Workspace.Deference.Contrib.CalledOffLearner.spaced
#print axioms Workspace.Deference.Contrib.CalledOffLearner.sum_affine
#print axioms Workspace.Deference.Contrib.CalledOffLearner.sum_range_ge
#print axioms Workspace.Deference.Contrib.CalledOffLearner.sum_range_le
#print axioms Workspace.Deference.Contrib.CalledOffLearner.avg_ge
#print axioms Workspace.Deference.Contrib.CalledOffLearner.avg_le
#print axioms Workspace.Deference.Contrib.CalledOffLearner.thr_count
#print axioms Workspace.Deference.Contrib.CalledOffLearner.lval
#print axioms Workspace.Deference.Contrib.CalledOffLearner.rval
#print axioms Workspace.Deference.Contrib.CalledOffLearner.eVal
#print axioms Workspace.Deference.Contrib.CalledOffLearner.lval_nil
#print axioms Workspace.Deference.Contrib.CalledOffLearner.rval_nil
#print axioms Workspace.Deference.Contrib.CalledOffLearner.lval_cons
#print axioms Workspace.Deference.Contrib.CalledOffLearner.rval_cons
#print axioms Workspace.Deference.Contrib.CalledOffLearner.lval_append
#print axioms Workspace.Deference.Contrib.CalledOffLearner.rval_append
#print axioms Workspace.Deference.Contrib.CalledOffLearner.den_eVal
#print axioms Workspace.Deference.Contrib.CalledOffLearner.rank_eVal
#print axioms Workspace.Deference.Contrib.CalledOffLearner.lval_eq_rval
#print axioms Workspace.Deference.Contrib.CalledOffLearner.scaled
#print axioms Workspace.Deference.Contrib.CalledOffLearner.scaled_value
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Acct
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Acct.le_d
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Acct.eWealth
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Acct.rank_eWealth
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Acct.trades
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Acct.rank_trades
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Acct.trader
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Acct.strat_at
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Acct.strat_off
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Acct.G
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Acct.rgain
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Acct.wealth
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Acct.G_nil
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Acct.rgain_nil
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Acct.den_eWealth
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Acct.value_at
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Acct.value_off
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Acct.epi
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Acct.epi_spec
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Acct.lt_epi_iff
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Acct.epi_at
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Acct.netWorth_eq
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Acct.wealth_sum
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Acct.wealth_const
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Acct.Hyp
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Acct.Hyp.z_ge
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Acct.Hyp.rgain_ge_neg_three
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Acct.Hyp.wealth_pos
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Acct.Hyp.nw_decomp
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Acct.Hyp.bddBelow
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Acct.Hyp.wealth_bdd
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Acct.Hyp.exp_le_wealth
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Acct.Hyp.sum_le
#print axioms Workspace.Deference.Contrib.CalledOffLearner.savg_def
#print axioms Workspace.Deference.Contrib.CalledOffLearner.limsup_of_sum_le
#print axioms Workspace.Deference.Contrib.CalledOffLearner.savg_vanish
#print axioms Workspace.Deference.Contrib.CalledOffLearner.avg_gain_ge
#print axioms Workspace.Deference.Contrib.CalledOffLearner.payout_of_iff
#print axioms Workspace.Deference.Contrib.CalledOffLearner.TBet
#print axioms Workspace.Deference.Contrib.CalledOffLearner.TBet.bet
#print axioms Workspace.Deference.Contrib.CalledOffLearner.TBet.ηr_pos
#print axioms Workspace.Deference.Contrib.CalledOffLearner.TBet.ηr_le_one
#print axioms Workspace.Deference.Contrib.CalledOffLearner.TBet.meshr_pos
#print axioms Workspace.Deference.Contrib.CalledOffLearner.TBet.pair
#print axioms Workspace.Deference.Contrib.CalledOffLearner.TBet.units
#print axioms Workspace.Deference.Contrib.CalledOffLearner.TBet.rank_pair
#print axioms Workspace.Deference.Contrib.CalledOffLearner.TBet.mem_pair
#print axioms Workspace.Deference.Contrib.CalledOffLearner.TBet.mem_units
#print axioms Workspace.Deference.Contrib.CalledOffLearner.TBet.units_ne_nil
#print axioms Workspace.Deference.Contrib.CalledOffLearner.TBet.a
#print axioms Workspace.Deference.Contrib.CalledOffLearner.TBet.b
#print axioms Workspace.Deference.Contrib.CalledOffLearner.TBet.bet_fc
#print axioms Workspace.Deference.Contrib.CalledOffLearner.TBet.bet_gt
#print axioms Workspace.Deference.Contrib.CalledOffLearner.TBet.lval_pair
#print axioms Workspace.Deference.Contrib.CalledOffLearner.TBet.rval_pair
#print axioms Workspace.Deference.Contrib.CalledOffLearner.TBet.lval_units
#print axioms Workspace.Deference.Contrib.CalledOffLearner.TBet.rval_units
#print axioms Workspace.Deference.Contrib.CalledOffLearner.TBet.Ym
#print axioms Workspace.Deference.Contrib.CalledOffLearner.TBet.forecast
#print axioms Workspace.Deference.Contrib.CalledOffLearner.TBet.z
#print axioms Workspace.Deference.Contrib.CalledOffLearner.TBet.Ym_mem
#print axioms Workspace.Deference.Contrib.CalledOffLearner.TBet.acct
#print axioms Workspace.Deference.Contrib.CalledOffLearner.TBet.acct_unit_pos
#print axioms Workspace.Deference.Contrib.CalledOffLearner.TBet.acct_unit_neg
#print axioms Workspace.Deference.Contrib.CalledOffLearner.TBet.Hyp
#print axioms Workspace.Deference.Contrib.CalledOffLearner.TBet.Hyp.forecast_mem
#print axioms Workspace.Deference.Contrib.CalledOffLearner.TBet.Hyp.z_sq
#print axioms Workspace.Deference.Contrib.CalledOffLearner.TBet.Hyp.acctHyp
#print axioms Workspace.Deference.Contrib.CalledOffLearner.TBet.Hyp.sum_le
#print axioms Workspace.Deference.Contrib.CalledOffLearner.TBet.Reads
#print axioms Workspace.Deference.Contrib.CalledOffLearner.TBet.Reads.Ym_sub
#print axioms Workspace.Deference.Contrib.CalledOffLearner.sum_ι_menu
#print axioms Workspace.Deference.Contrib.CalledOffLearner.menu_sum_le
#print axioms Workspace.Deference.Contrib.CalledOffLearner.menu_bias_le
#print axioms Workspace.Deference.Contrib.CalledOffLearner.menu_unbiased
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Learner
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Learner.c0
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Learner.off
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Learner.Stilde
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Learner.c0_pos
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Learner.Stilde_mem
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Learner.fhat
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Learner.toWindow
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Learner.g_sub_S
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Learner.l1
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Learner.l2
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Learner.l3
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Learner.T1
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Acct.Hyp.wealth_le_pow
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Acct.Hyp.not_exploits_of_flat
#print axioms Workspace.Deference.Contrib.CalledOffLearner.gain_eq_zero
#print axioms Workspace.Deference.Contrib.CalledOffLearner.TBet.Hyp.not_exploits_of_flat
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.atA
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.atR
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.atH
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.bot
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.w₁
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.w₂
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.u₁
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.u₂
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.market
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.litA
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.litR
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.process
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.holds_bot
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.payout_bot
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.market_mem
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.mem_D
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.cons_A
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.cons_R
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.cons_H
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.w1_A
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.w1_R
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.w1_H
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.w2_H
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.u1_A
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.u2_A
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.u1_R
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.u2_R
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.u1_eq
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.u2_eq
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.w1_consistent
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.yy
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.thrS
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.thrL
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.thrS_iff
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.thrL_iff
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.fam
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.eta_le_half
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.fc_zero
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.fc_ratio
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.inner_zero
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.payout_01
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.Ok
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.Ok.hyp
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.Ok.flat
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.Ok.not_exploits
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.Ym_half
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.reads_half
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.mesh_small
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.forecast_half
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.market_and_bot
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.forecast_bot
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.market_R
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.market_A
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.sP
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.sA
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.sR
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.bS
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.bA
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.bR
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.okBotS
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.okBotL
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.okS
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.okA
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.okR
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.learner
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.cnt_period
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.div_period
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.divP
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.divA
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.divR
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.fhat_ref
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.fhat_own
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.b1
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.b2
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.balance
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.T1
#print axioms Workspace.Deference.Contrib.CalledOffLearner.Wit.early_wrong
