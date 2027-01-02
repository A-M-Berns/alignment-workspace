/-
# The leakage is the harm

Round `prompts/2027-01-02-conduct-window-and-her-act/`, follow-up (`PROMPT-followup.md`).  The
statement, with what it rests on and what it does not give, is
`projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/STATEMENT.md`;
the proofs on paper are in `LEAKAGE.md` beside it.  It adds to `ConductWindow.lean` and changes
no declaration of it.

**One claim, one occasion** (`sgn`, `hsw`, `dval`, `lk`, `dval_ge`, `dval_neg_iff`,
`dval_approach`, `dval_guard`, `lk_eq_ite`, `lk_mul_abs`).  Her price of a claim is `p` before
his conduct and `Q` after; his conditional price is `X`.  A bettor offers her a bet at odds `t`:
she holds `sgn (p - t)` before and `sgn (Q - t)` after, so her position changes by
`hsw p Q t`, and its value by his book changes by `dval p Q X t = hsw p Q t * (X - t)`.  The
**leakage** `lk p Q X` is `2 * |X - Q|` where she moved past his price or away from it
(`(Q - p) * (X - Q) < 0`) and `0` elsewhere.  No odds lose more than the leakage; some odds
lose where, and only where, the leakage is positive; the loss comes within any `ε` of the
leakage; and against the leakage of her move itself, `leak (Q - p) (X - Q)`, the loss times the
size of her move is at most the size of the change in her position times that leakage.

**Soundness at sequence level** (`wcell`, `his_wresid`, `leakage_sound`).  Cells with his
families, as in `OnePriceAcrossBooks.his_resid`, and for each cell a selection weight: a feature
of rank at most the forecast day with value in `[0, 1]`.  A bettor who, in cell `c`, offers odds
`tc c` with that selection gains `-(w * hsw) * (y - t)` from the change in her position.  If no
weighted account trader of any cell exploits his market, the bettor's gain, less the selected
leakage, is at most a constant plus any positive multiple of the selected change in her
position.

**Completeness at sequence level** (`tat`, `Wat`, `pw_core`, `hsw_at`, `attain_core`,
`leakage_attained`).  The bettor who offers odds `θ` inside her new price and selects with
weight `min 1 (u₊ / κ)`, `u` the amount by which she stands past his price, gains at least the
leakage less `2 θ + κ / 2` an occasion, less a constant and any positive multiple of its
selected mass, if the weighted account traders with that weight do not exploit his market.

**That the hypothesis on his market can be met** (`exists_market_weighted`).  For every
deductive process, every finite family of cells and every family of weights there is a market
with prices in `[0, 1]` that no weighted account trader of any cell exploits.

**Exploration** (`lk_le_two`, `lk_le_guard`, `explore_split`, `leakage_explore`).  The leakage
of a claim is at most `2`; on an occasion whose guard holds with tolerance `τ` and whose move is
at least `g` it is at most `2 τ / g`; so the total leakage is at most twice the number of
exploration occasions plus the guarded term.

**On a record that his prices feed** (`sound_on_coupled_run`).  Families, weights, sampled
occasions and cells that are functions of the deductive process; a family of traders reading the
process causally that lists the weighted account traders; a causal record rule.  If every run of
the rule settles the families, the conclusion of `leakage_sound` holds along the run that
`FirmOverTraders.exists_coupled_run` gives.  That the weighted account traders are causal
functions of the process is a hypothesis here, not a result.

**Witnesses** (`LkWit`, `RunWit`).  `LkWit.sound` and `LkWit.attained` inhabit the hypothesis
packages of `leakage_sound` and `leakage_attained` on the market of `CalledOffLearner.Wit`, with
one cell in which her price goes from `0` to `3/4` against his `1/2` from occasion `1` on:
`LkWit.leak_half`, the leakage there is `1/2`.  `LkWit.explore` inhabits `leakage_explore`.
`RunWit.holds` inhabits `sound_on_coupled_run` with a rule that writes the record of that
witness whatever the prices.

Not here: the guard as a condition on his menu and the cells he prices below the floor; that
any weighted account trader is a causal function of the record, or efficiently computable; a
rule in the witness of the coupled run that reads the prices; anything with probability; a rate.

Names are provisional (`AGENTS.md` standard 6).
-/
import Workspace.Deference.Contrib.ConductWindow

namespace Workspace.Deference.Contrib.LeakageHarm

open LogicalInduction
open Workspace.Deference.Contrib.DesignTheorem (M M_nonneg)
open Workspace.Deference.Contrib.DesignExploration
open Workspace.Deference.Contrib.CalledOffBet
open Workspace.Deference.Contrib.CalledOffLearner
open Workspace.Deference.Contrib.InductorUseful
open Workspace.Deference.Contrib.WeightedBet
open Workspace.Deference.Contrib.OnePriceAcrossBooks
open Workspace.Deference.Contrib.FirmOverTraders (Causal marketOf marketOf_range
  exists_coupled_run)

/-! ## One claim, one occasion -/

/-- The sign of a real number. -/
noncomputable def sgn (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0

theorem sgn_of_pos {x : ℝ} (h : 0 < x) : sgn x = 1 := if_pos h

theorem sgn_of_neg {x : ℝ} (h : x < 0) : sgn x = -1 := by
  unfold sgn
  rw [if_neg (not_lt.2 h.le), if_pos h]

theorem sgn_zero : sgn 0 = 0 := by
  unfold sgn
  simp

theorem sgn_neg (x : ℝ) : sgn (-x) = -sgn x := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [sgn_of_neg h, sgn_of_pos (by linarith : (0 : ℝ) < -x)]
    norm_num
  · rw [h, neg_zero, sgn_zero, neg_zero]
  · rw [sgn_of_pos h, sgn_of_neg (by linarith : -x < 0)]

theorem abs_sgn_le (x : ℝ) : |sgn x| ≤ 1 := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [sgn_of_neg h]
    norm_num
  · rw [h, sgn_zero]
    norm_num
  · rw [sgn_of_pos h]
    norm_num

/-- **The change in her position** in the bet at odds `t`, her price going from `p` to `Q`:
she buys one unit above the odds and sells one below. -/
noncomputable def hsw (p Q t : ℝ) : ℝ := sgn (Q - t) - sgn (p - t)

theorem hsw_swap (p Q t : ℝ) : hsw Q p t = -hsw p Q t := by
  unfold hsw
  ring

theorem hsw_self (p t : ℝ) : hsw p p t = 0 := by
  unfold hsw
  ring

theorem hsw_refl (p Q t : ℝ) : hsw (-p) (-Q) (-t) = -hsw p Q t := by
  unfold hsw
  rw [show -Q - -t = -(Q - t) by ring, show -p - -t = -(p - t) by ring, sgn_neg, sgn_neg]
  ring

theorem hsw_up {p Q : ℝ} (h : p ≤ Q) (t : ℝ) :
    0 ≤ hsw p Q t ∧ hsw p Q t ≤ 2 ∧ (t < p → hsw p Q t = 0) ∧ (Q < t → hsw p Q t = 0) := by
  unfold hsw sgn
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> intros <;>
    first
      | (norm_num; done)
      | (exfalso; linarith)

theorem hsw_mid {p Q t : ℝ} (h1 : p < t) (h2 : t < Q) : hsw p Q t = 2 := by
  unfold hsw
  rw [sgn_of_pos (by linarith : (0 : ℝ) < Q - t), sgn_of_neg (by linarith : p - t < 0)]
  norm_num

/-- **The change in the value of her position by his book**, at odds `t`. -/
noncomputable def dval (p Q X t : ℝ) : ℝ := hsw p Q t * (X - t)

theorem dval_refl (p Q X t : ℝ) : dval (-p) (-Q) (-X) (-t) = dval p Q X t := by
  unfold dval
  rw [hsw_refl]
  ring

/-- **The leakage** of an occasion: twice the distance from her new price to his, where she
moved past his price or away from it. -/
noncomputable def lk (p Q X : ℝ) : ℝ := 2 * leak (sgn (Q - p)) (X - Q)

theorem lk_nonneg (p Q X : ℝ) : 0 ≤ lk p Q X := by
  have := leak_nonneg (sgn (Q - p)) (X - Q)
  unfold lk
  linarith

theorem lk_up {p Q : ℝ} (h : p < Q) (X : ℝ) : lk p Q X = 2 * max 0 (Q - X) := by
  unfold lk leak
  rw [sgn_of_pos (by linarith : (0 : ℝ) < Q - p), one_mul, neg_sub]

theorem lk_down {p Q : ℝ} (h : Q < p) (X : ℝ) : lk p Q X = 2 * max 0 (X - Q) := by
  unfold lk leak
  rw [sgn_of_neg (by linarith : Q - p < 0), show -(-1 * (X - Q)) = X - Q by ring]

theorem lk_self (p X : ℝ) : lk p p X = 0 := by
  unfold lk leak
  rw [sub_self, sgn_zero, zero_mul, neg_zero, max_self, mul_zero]

theorem lk_refl (p Q X : ℝ) : lk (-p) (-Q) (-X) = lk p Q X := by
  unfold lk
  rw [show -Q - -p = -(Q - p) by ring, show -X - -Q = -(X - Q) by ring, sgn_neg, leak_neg]

/-- The leakage in the form `2 |e| · 1[d e < 0]`. -/
theorem lk_eq_ite (p Q X : ℝ) :
    lk p Q X = if (Q - p) * (X - Q) < 0 then 2 * |X - Q| else 0 := by
  rcases lt_trichotomy p Q with h | h | h
  · rw [lk_up h]
    rcases lt_or_ge X Q with hX | hX
    · have h1 : (Q - p) * (X - Q) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
      have h2 : (0 : ℝ) ≤ Q - X := by linarith
      rw [if_pos h1, max_eq_right h2, abs_of_neg (by linarith : X - Q < 0)]
      ring
    · have h1 : ¬ (Q - p) * (X - Q) < 0 :=
        not_lt.2 (mul_nonneg (by linarith) (by linarith))
      have h2 : Q - X ≤ 0 := by linarith
      rw [if_neg h1, max_eq_left h2, mul_zero]
  · subst h
    rw [lk_self, sub_self, zero_mul, if_neg (lt_irrefl 0)]
  · rw [lk_down h]
    rcases lt_or_ge Q X with hX | hX
    · have h1 : (Q - p) * (X - Q) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
      have h2 : (0 : ℝ) ≤ X - Q := by linarith
      rw [if_pos h1, max_eq_right h2, abs_of_pos (by linarith : 0 < X - Q)]
    · have h1 : ¬ (Q - p) * (X - Q) < 0 :=
        not_lt.2 (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
      have h2 : X - Q ≤ 0 := by linarith
      rw [if_neg h1, max_eq_left h2, mul_zero]

theorem dval_ge_up {p Q : ℝ} (h : p ≤ Q) (X t : ℝ) :
    -(2 * max 0 (Q - X)) ≤ dval p Q X t := by
  obtain ⟨h0, h2, hl, hr⟩ := hsw_up h t
  have m0 := le_max_left (0 : ℝ) (Q - X)
  have m1 := le_max_right (0 : ℝ) (Q - X)
  unfold dval
  rcases lt_or_ge t p with ht | ht
  · rw [hl ht]
    linarith
  rcases lt_or_ge Q t with ht' | ht'
  · rw [hr ht']
    linarith
  rcases le_total t X with hX | hX
  · have := mul_nonneg h0 (sub_nonneg.2 hX)
    linarith
  · nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hX)]

/-- **No odds lose more than the leakage.** -/
theorem dval_ge (p Q X t : ℝ) : -lk p Q X ≤ dval p Q X t := by
  rcases lt_trichotomy p Q with h | h | h
  · rw [lk_up h]
    exact dval_ge_up h.le X t
  · subst h
    rw [lk_self]
    unfold dval
    rw [hsw_self]
    simp
  · have := dval_ge_up (p := -p) (Q := -Q) (by linarith) (-X) (-t)
    rw [dval_refl, show -Q - -X = X - Q by ring] at this
    rw [lk_down h]
    exact this

theorem dval_approach_up {p Q X : ℝ} (h : p < Q) (hX : X < Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, p < t ∧ t < Q ∧ dval p Q X t < -lk p Q X + ε := by
  obtain ⟨m, hm⟩ : ∃ m, m = max (max p X) (Q - ε / 2) := ⟨_, rfl⟩
  have hmQ : m < Q := by
    rw [hm]
    exact max_lt (max_lt h hX) (by linarith)
  have hmp : p ≤ m := by
    rw [hm]
    exact (le_max_left p X).trans (le_max_left _ _)
  have hme : Q - ε / 2 ≤ m := by
    rw [hm]
    exact le_max_right _ _
  refine ⟨(m + Q) / 2, by linarith, by linarith, ?_⟩
  unfold dval
  rw [hsw_mid (by linarith : p < (m + Q) / 2) (by linarith : (m + Q) / 2 < Q), lk_up h,
    max_eq_right (by linarith : (0 : ℝ) ≤ Q - X)]
  linarith

/-- **The loss comes within any `ε` of the leakage**, where she moved past his price or away
from it. -/
theorem dval_approach {p Q X : ℝ} (h : (Q - p) * (X - Q) < 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, dval p Q X t < -lk p Q X + ε := by
  rcases lt_trichotomy p Q with hpQ | hpQ | hpQ
  · have hX : X < Q := by
      by_contra hn
      have := mul_nonneg (sub_nonneg.2 hpQ.le) (sub_nonneg.2 (not_lt.1 hn))
      linarith
    obtain ⟨t, _, _, ht⟩ := dval_approach_up hpQ hX hε
    exact ⟨t, ht⟩
  · subst hpQ
    rw [sub_self, zero_mul] at h
    exact absurd h (lt_irrefl _)
  · have hX : Q < X := by
      by_contra hn
      have := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hpQ.le) (sub_nonpos.2 (not_lt.1 hn))
      linarith
    obtain ⟨t, _, _, ht⟩ :=
      dval_approach_up (p := -p) (Q := -Q) (X := -X) (by linarith) (by linarith) hε
    refine ⟨-t, ?_⟩
    have e := dval_refl p Q X (-t)
    rw [neg_neg] at e
    rw [← e, ← lk_refl p Q X]
    exact ht

/-- **Some odds lose exactly where the leakage is positive**: a bet on the claim at some odds
is made worse by his book if and only if she moved past his price or away from it. -/
theorem dval_neg_iff (p Q X : ℝ) : (∃ t, dval p Q X t < 0) ↔ (Q - p) * (X - Q) < 0 := by
  constructor
  · rintro ⟨t, ht⟩
    by_contra hn
    have := dval_ge p Q X t
    rw [lk_eq_ite, if_neg hn] at this
    linarith
  · intro h
    have hl : 0 < lk p Q X := by
      rw [lk_eq_ite, if_pos h]
      have hne : X - Q ≠ 0 := fun e => by
        rw [e, mul_zero] at h
        exact lt_irrefl _ h
      have := abs_pos.2 hne
      linarith
    obtain ⟨t, ht⟩ := dval_approach h hl
    exact ⟨t, by linarith⟩

theorem dval_guard_up {p Q : ℝ} (h : p ≤ Q) (X t : ℝ) :
    -(dval p Q X t) * (Q - p) ≤ hsw p Q t * leak (Q - p) (X - Q) := by
  obtain ⟨h0, h2, hl, hr⟩ := hsw_up h t
  have m0 : 0 ≤ leak (Q - p) (X - Q) := leak_nonneg _ _
  have m1 : -((Q - p) * (X - Q)) ≤ leak (Q - p) (X - Q) := le_max_right _ _
  unfold dval
  rcases lt_or_ge t p with ht | ht
  · rw [hl ht]
    simp
  rcases lt_or_ge Q t with ht' | ht'
  · rw [hr ht']
    simp
  have a1 : (t - X) * (Q - p) ≤ leak (Q - p) (X - Q) := by
    rcases le_total t X with hX | hX
    · have := mul_nonneg (sub_nonneg.2 hX) (sub_nonneg.2 h)
      nlinarith
    · nlinarith [mul_nonneg (sub_nonneg.2 ht') (sub_nonneg.2 h)]
  nlinarith [mul_le_mul_of_nonneg_left a1 h0]

/-- **Under a guard with a tolerance.**  The loss at odds `t`, times the size of her move, is
at most the size of the change in her position times the leakage of her move. -/
theorem dval_guard (p Q X t : ℝ) :
    -(dval p Q X t) * |Q - p| ≤ |hsw p Q t| * leak (Q - p) (X - Q) := by
  rcases le_total p Q with h | h
  · have := dval_guard_up h X t
    rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg (hsw_up h t).1]
    exact this
  · have := dval_guard_up (p := -p) (Q := -Q) (by linarith) (-X) (-t)
    rw [dval_refl, hsw_refl, show -Q - -p = -(Q - p) by ring,
      show -X - -Q = -(X - Q) by ring, leak_neg] at this
    have hh : hsw p Q t ≤ 0 := by
      have h' := (hsw_up (p := -p) (Q := -Q) (by linarith) (-t)).1
      rw [hsw_refl] at h'
      linarith
    rw [abs_of_nonpos (sub_nonpos.2 h), abs_of_nonpos hh]
    linarith

/-- The leakage times the size of her move is twice the leakage of her move. -/
theorem lk_mul_abs (p Q X : ℝ) : lk p Q X * |Q - p| = 2 * leak (Q - p) (X - Q) := by
  rcases lt_trichotomy p Q with h | h | h
  · rw [lk_up h, abs_of_pos (sub_pos.2 h)]
    unfold leak
    rcases le_total X Q with hX | hX
    · have h1 : (0 : ℝ) ≤ Q - X := by linarith
      have h2 : (0 : ℝ) ≤ -((Q - p) * (X - Q)) := by
        nlinarith [mul_nonneg (sub_nonneg.2 h.le) (sub_nonneg.2 hX)]
      rw [max_eq_right h1, max_eq_right h2]
      ring
    · have h1 : Q - X ≤ 0 := by linarith
      have h2 : -((Q - p) * (X - Q)) ≤ 0 := by
        nlinarith [mul_nonneg (sub_nonneg.2 h.le) (sub_nonneg.2 hX)]
      rw [max_eq_left h1, max_eq_left h2]
      ring
  · subst h
    rw [lk_self, sub_self]
    unfold leak
    simp
  · rw [lk_down h, abs_of_neg (sub_neg.2 h)]
    unfold leak
    rcases le_total X Q with hX | hX
    · have h1 : X - Q ≤ 0 := by linarith
      have h2 : -((Q - p) * (X - Q)) ≤ 0 := by
        nlinarith [mul_nonneg (sub_nonneg.2 h.le) (sub_nonneg.2 hX)]
      rw [max_eq_left h1, max_eq_left h2]
      ring
    · have h1 : (0 : ℝ) ≤ X - Q := by linarith
      have h2 : (0 : ℝ) ≤ -((Q - p) * (X - Q)) := by
        nlinarith [mul_nonneg (sub_nonneg.2 h.le) (sub_nonneg.2 hX)]
      rw [max_eq_right h1, max_eq_right h2]
      ring

/-! ## Soundness at sequence level -/

/-- One cell with a weight and a stake `x` of either sign. -/
theorem wcell {T : TBet} {P : History} {DP : DeductiveProcess} {W : ℕ → EF} (h : T.Hyp P DP)
    (hW : ∀ k, (W k).rank ≤ T.d k) (hw : ∀ k, 0 ≤ (W k).denote P ∧ (W k).denote P ≤ 1)
    (hne : ∀ up, WNoExploit T W hW P DP up) (x : ℝ) :
    SubLin (fun k => |x| * wmass T P W k)
      (fun k => ι T.r k * ((W k).denote P * (x * (T.Ym k - T.forecast P k)))) := by
  rcases le_total 0 x with hx | hx
  · refine (subLin_scale (abs_nonneg x) (wside h hW hw true (hne true))).mono
      fun k => le_of_eq ?_
    simp only [TBet.z, sg, if_true]
    rw [abs_of_nonneg hx]
    ring
  · refine (subLin_scale (abs_nonneg x) (wside h hW hw false (hne false))).mono
      fun k => le_of_eq ?_
    simp only [TBet.z, sg, Bool.false_eq_true, if_false]
    rw [abs_of_nonpos hx]
    ring

/-- **His residual against a weighted stake.**  Cells with his families, a weight per cell that
is a feature of the forecast day's prices with value in `[0, 1]`, and a stake `x c` per cell.
If no weighted account trader of any cell exploits his market, the weighted stake's profit at
his prices is at most a constant plus any positive multiple of its mass. -/
theorem his_wresid {A : Type*} [Fintype A] [DecidableEq A] (Tm : A → TBet) {P : History}
    {DP : DeductiveProcess} {s : ℕ → Bool} {cell : ℕ → A}
    (hr : ∀ c k, (Tm c).r k = true ↔ (s k = true ∧ cell k = c))
    (hyp : ∀ c, (Tm c).Hyp P DP) (W : A → ℕ → EF)
    (hW : ∀ c k, (W c k).rank ≤ (Tm c).d k)
    (hw : ∀ c k, 0 ≤ (W c k).denote P ∧ (W c k).denote P ≤ 1)
    (hne : ∀ c up, WNoExploit (Tm c) (W c) (hW c) P DP up) (x : A → ℝ) :
    SubLin (fun k => ι s k * (|x (cell k)| * (W (cell k) k).denote P))
      (fun k => ι s k * ((W (cell k) k).denote P *
        (x (cell k) * ((Tm (cell k)).Ym k - (Tm (cell k)).forecast P k)))) := by
  have hc := fun c => wcell (hyp c) (hW c) (hw c) (hne c) (x c)
  refine (subLin_mass_mono (fun k => le_of_eq ?_) (subLin_sum hc)).mono fun k => le_of_eq ?_
  · show ∑ c, |x c| * wmass (Tm c) P (W c) k = _
    rw [← sum_cells hr (fun c => |x c| * (W c k).denote P) k]
    exact Finset.sum_congr rfl fun c _ => by
      unfold wmass
      ring
  · show _ = ∑ c, ι (Tm c).r k *
      ((W c k).denote P * (x c * ((Tm c).Ym k - (Tm c).forecast P k)))
    rw [sum_cells hr
      (fun c => (W c k).denote P * (x c * ((Tm c).Ym k - (Tm c).forecast P k))) k]

/-- **Soundness: no bettor his market reads gains more than the leakage from the changes in her
position.**  In cell `c` her price goes from `pc c` to `Qc c`; the bettor offers odds `tc c`
and selects with the weight `W c k`.  Its gain on a sampled occasion is
`-(w * hsw) * (y - t)`.  If no weighted account trader of any cell exploits his market, the
gain less the selected leakage is at most a constant plus any positive multiple of the selected
change in her position.  Nothing is assumed of her. -/
theorem leakage_sound {A : Type*} [Fintype A] [DecidableEq A] (Tm : A → TBet) {PA : History}
    {DPA : DeductiveProcess} {s : ℕ → Bool} {cell : ℕ → A}
    (hr : ∀ c k, (Tm c).r k = true ↔ (s k = true ∧ cell k = c))
    (hyp : ∀ c, (Tm c).Hyp PA DPA) (W : A → ℕ → EF)
    (hW : ∀ c k, (W c k).rank ≤ (Tm c).d k)
    (hw : ∀ c k, 0 ≤ (W c k).denote PA ∧ (W c k).denote PA ≤ 1)
    (hne : ∀ c up, WNoExploit (Tm c) (W c) (hW c) PA DPA up)
    (pc Qc tc : A → ℝ) (y : ℕ → ℝ) (hy : ∀ k, s k = true → (Tm (cell k)).Ym k = y k) :
    SubLin
      (fun k => ι s k *
        (|hsw (pc (cell k)) (Qc (cell k)) (tc (cell k))| * (W (cell k) k).denote PA))
      (fun k => ι s k *
          (-((W (cell k) k).denote PA * hsw (pc (cell k)) (Qc (cell k)) (tc (cell k))) *
            (y k - tc (cell k))) -
        ι s k * ((W (cell k) k).denote PA *
          lk (pc (cell k)) (Qc (cell k)) ((Tm (cell k)).forecast PA k))) := by
  have h := his_wresid Tm hr hyp W hW hw hne (fun c => -hsw (pc c) (Qc c) (tc c))
  refine (subLin_mass_mono (fun k => le_of_eq ?_) h).mono fun k => ?_
  · show ι s k * (|-hsw (pc (cell k)) (Qc (cell k)) (tc (cell k))| * (W (cell k) k).denote PA) =
      ι s k * (|hsw (pc (cell k)) (Qc (cell k)) (tc (cell k))| * (W (cell k) k).denote PA)
    rw [abs_neg]
  · show _ ≤ ι s k * ((W (cell k) k).denote PA *
      (-hsw (pc (cell k)) (Qc (cell k)) (tc (cell k)) *
        ((Tm (cell k)).Ym k - (Tm (cell k)).forecast PA k)))
    by_cases hs : s k = true
    · rw [ι_of_true hs, hy k hs]
      have hd := dval_ge (pc (cell k)) (Qc (cell k)) ((Tm (cell k)).forecast PA k) (tc (cell k))
      unfold dval at hd
      have h0 := (hw (cell k) k).1
      nlinarith [mul_le_mul_of_nonneg_left hd h0]
    · have hs' : s k = false := by simpa using hs
      rw [ι_of_false hs']
      simp

/-- **A market that no weighted account trader of any cell exploits exists**, for every
deductive process, every finite family of cells and every family of weights. -/
theorem exists_market_weighted {A : Type*} [Fintype A] [Nonempty A] (DP : DeductiveProcess)
    (Tm : A → TBet) (W : A → ℕ → EF) (hW : ∀ c k, (W c k).rank ≤ (Tm c).d k) :
    ∃ P : History, (∀ day phi, 0 ≤ P day phi ∧ P day phi ≤ 1) ∧
      ∀ c up, WNoExploit (Tm c) (W c) (hW c) P DP up := by
  obtain ⟨f, hf⟩ := exists_surjective_nat (A × Bool × ℕ × ℚ)
  obtain ⟨P, hP, hne⟩ := FirmOverTraders.exists_market DP
    (fun n => (wacct ((Tm (f n).1).acct (f n).2.1 (f n).2.2.1) (W (f n).1)
      (hW (f n).1)).trader (f n).2.2.2)
  refine ⟨P, hP, fun c up j _ ε _ _ => ?_⟩
  obtain ⟨n, hn⟩ := hf (c, up, j, ε)
  have := hne n
  rw [hn] at this
  exact this

/-! ## Completeness at sequence level -/

/-- **The attaining odds**: `θ` inside her new price, on the side she came from. -/
noncomputable def tat (p Q θ : ℝ) : ℝ := Q - sgn (Q - p) * θ

/-- **The attaining selection**, as a feature of the forecast day's prices: `min 1 (u₊ / κ)`,
`u` the amount by which her new price `Q` stands past his forecast in the direction of her
move. -/
def Wat (T : TBet) (κ p Q : ℚ) (k : ℕ) : EF :=
  if p < Q then
    eMin (EF.const 1) (EF.mul (EF.const κ⁻¹)
      (EF.max (EF.const 0) (eSub (EF.const Q) (eForecast T k))))
  else if Q < p then
    eMin (EF.const 1) (EF.mul (EF.const κ⁻¹)
      (EF.max (EF.const 0) (eSub (eForecast T k) (EF.const Q))))
  else EF.const 0

theorem rank_Wat (T : TBet) (κ p Q : ℚ) (k : ℕ) : (Wat T κ p Q k).rank ≤ T.d k := by
  unfold Wat
  split_ifs
  · exact rk_min (rk_const _ _) (rk_mul (rk_const _ _) (rk_max (rk_const _ _)
      (rk_sub (rk_const _ _) (rank_eForecast T k))))
  · exact rk_min (rk_const _ _) (rk_mul (rk_const _ _) (rk_max (rk_const _ _)
      (rk_sub (rank_eForecast T k) (rk_const _ _))))
  · exact rk_const _ _

theorem den_Wat (T : TBet) (κ p Q : ℚ) (P : History) (k : ℕ) :
    (Wat T κ p Q k).denote P =
      pw (κ : ℝ) (sgn ((Q : ℝ) - (p : ℝ)) * ((Q : ℝ) - T.forecast P k)) := by
  unfold Wat
  split_ifs with h1 h2
  · have hp : (0 : ℝ) < (Q : ℝ) - (p : ℝ) := by
      have : (p : ℝ) < (Q : ℝ) := by exact_mod_cast h1
      linarith
    rw [sgn_of_pos hp, one_mul]
    unfold pw
    simp only [d_min, d_mul, d_max, d_sub, den_eForecast, d_const]
    push_cast
    rfl
  · have hp : (Q : ℝ) - (p : ℝ) < 0 := by
      have : (Q : ℝ) < (p : ℝ) := by exact_mod_cast h2
      linarith
    rw [sgn_of_neg hp, show (-1 : ℝ) * ((Q : ℝ) - T.forecast P k) = T.forecast P k - (Q : ℝ) by
      ring]
    unfold pw
    simp only [d_min, d_mul, d_max, d_sub, den_eForecast, d_const]
    push_cast
    rfl
  · have hpq : p = Q := le_antisymm (not_lt.1 h2) (not_lt.1 h1)
    rw [hpq, sub_self, sgn_zero, zero_mul, pw_of_nonpos le_rfl, d_const]
    norm_num

theorem Wat_mem (T : TBet) {κ : ℚ} (hκ : 0 < κ) (p Q : ℚ) (P : History) (k : ℕ) :
    0 ≤ (Wat T κ p Q k).denote P ∧ (Wat T κ p Q k).denote P ≤ 1 := by
  rw [den_Wat]
  exact ⟨pw_nonneg (by exact_mod_cast hκ) _, pw_le_one _ _⟩

/-- The smoothed selection loses at most `κ / 2` of the leakage, and the odds `θ` inside her
price at most `2 θ`. -/
theorem pw_core {κ u θ : ℝ} (hκ : 0 < κ) (hθ : 0 ≤ θ) :
    2 * max 0 u - 2 * θ - κ / 2 ≤ 2 * pw κ u * (u - θ) := by
  rcases le_total u 0 with hu | hu
  · rw [pw_of_nonpos hu, max_eq_left hu]
    nlinarith
  · rw [max_eq_right hu]
    unfold pw
    rw [max_eq_right hu]
    rcases le_total κ u with hk | hk
    · have h1 : (1 : ℝ) ≤ κ⁻¹ * u := by
        rw [inv_mul_eq_div, one_le_div hκ]
        exact hk
      rw [min_eq_left h1]
      nlinarith
    · have hv1 : κ⁻¹ * u ≤ 1 := by
        rw [inv_mul_eq_div, div_le_one hκ]
        exact hk
      rw [min_eq_right hv1]
      obtain ⟨v, hv⟩ : ∃ v, v = κ⁻¹ * u := ⟨_, rfl⟩
      rw [← hv] at hv1 ⊢
      have huv : u = v * κ := by
        rw [hv]
        field_simp
      rw [huv]
      nlinarith [mul_nonneg hκ.le (sq_nonneg (v - 1 / 2)), mul_nonneg hθ (sub_nonneg.2 hv1)]

/-- At the attaining odds her position changes by two units in the direction of her move. -/
theorem hsw_at {p Q θ : ℝ} (hθ : 0 < θ) (hd : p ≠ Q → θ < |Q - p|) :
    hsw p Q (tat p Q θ) = 2 * sgn (Q - p) := by
  unfold tat
  rcases lt_trichotomy p Q with h | h | h
  · have hh := hd h.ne
    rw [abs_of_pos (sub_pos.2 h)] at hh
    rw [sgn_of_pos (sub_pos.2 h), one_mul, mul_one]
    exact hsw_mid (by linarith) (by linarith)
  · subst h
    rw [sub_self, sgn_zero, zero_mul, mul_zero]
    exact hsw_self _ _
  · have hh := hd h.ne'
    rw [abs_of_neg (sub_neg.2 h)] at hh
    rw [sgn_of_neg (sub_neg.2 h), hsw_swap Q p,
      hsw_mid (p := Q) (Q := p) (by linarith) (by linarith)]
    norm_num

/-- One occasion of the attaining bettor: the leakage, less `2 θ + κ / 2`, is at most its gain
at his price. -/
theorem attain_core {p Q X y θ κ : ℝ} (hκ : 0 < κ) (hθ : 0 ≤ θ) :
    lk p Q X - 2 * θ - κ / 2 ≤
      pw κ (sgn (Q - p) * (Q - X)) * (2 * sgn (Q - p) * (y - X)) -
        pw κ (sgn (Q - p) * (Q - X)) * (2 * sgn (Q - p)) * (y - tat p Q θ) := by
  unfold tat
  rcases lt_trichotomy p Q with h | h | h
  · rw [lk_up h, sgn_of_pos (sub_pos.2 h), one_mul]
    have := pw_core (u := Q - X) hκ hθ
    linarith
  · subst h
    rw [lk_self, sub_self, sgn_zero]
    nlinarith
  · rw [lk_down h, sgn_of_neg (sub_neg.2 h), show (-1 : ℝ) * (Q - X) = X - Q by ring]
    have := pw_core (u := X - Q) hκ hθ
    linarith

/-- **Completeness: the leakage is attained.**  In cell `c` her price goes from `pc c` to
`Qc c`, on a grid; the bettor offers the odds `θ` inside her new price and selects with the
weight `Wat`.  If no weighted account trader with that weight exploits his market, the leakage
less `2 θ + κ / 2` an occasion, less the bettor's gain, is at most a constant plus any positive
multiple of its selected mass.  Nothing is assumed of her. -/
theorem leakage_attained {A : Type*} [Fintype A] [DecidableEq A] (Tm : A → TBet) {PA : History}
    {DPA : DeductiveProcess} {s : ℕ → Bool} {cell : ℕ → A}
    (hr : ∀ c k, (Tm c).r k = true ↔ (s k = true ∧ cell k = c))
    (hyp : ∀ c, (Tm c).Hyp PA DPA) (pc Qc : A → ℚ) {κ : ℚ} (hκ : 0 < κ) {θ : ℝ} (hθ : 0 < θ)
    (hd : ∀ c, (pc c : ℝ) ≠ (Qc c : ℝ) → θ < |(Qc c : ℝ) - (pc c : ℝ)|)
    (hne : ∀ c up, WNoExploit (Tm c) (Wat (Tm c) κ (pc c) (Qc c))
      (rank_Wat (Tm c) κ (pc c) (Qc c)) PA DPA up)
    (y : ℕ → ℝ) (hy : ∀ k, s k = true → (Tm (cell k)).Ym k = y k) :
    SubLin
      (fun k => ι s k *
        (2 * (Wat (Tm (cell k)) κ (pc (cell k)) (Qc (cell k)) k).denote PA))
      (fun k => ι s k *
          (lk (pc (cell k)) (Qc (cell k)) ((Tm (cell k)).forecast PA k) - 2 * θ - (κ : ℝ) / 2) -
        ι s k *
          (-((Wat (Tm (cell k)) κ (pc (cell k)) (Qc (cell k)) k).denote PA *
              hsw (pc (cell k)) (Qc (cell k)) (tat (pc (cell k)) (Qc (cell k)) θ)) *
            (y k - tat (pc (cell k)) (Qc (cell k)) θ))) := by
  have h := his_wresid Tm hr hyp (fun c => Wat (Tm c) κ (pc c) (Qc c))
    (fun c => rank_Wat (Tm c) κ (pc c) (Qc c))
    (fun c k => Wat_mem (Tm c) hκ (pc c) (Qc c) PA k) hne
    (fun c => 2 * sgn ((Qc c : ℝ) - (pc c : ℝ)))
  refine (subLin_mass_mono (fun k => ?_) h).mono fun k => ?_
  · show ι s k * (|2 * sgn ((Qc (cell k) : ℝ) - (pc (cell k) : ℝ))| *
        (Wat (Tm (cell k)) κ (pc (cell k)) (Qc (cell k)) k).denote PA) ≤
      ι s k * (2 * (Wat (Tm (cell k)) κ (pc (cell k)) (Qc (cell k)) k).denote PA)
    have h1 : |2 * sgn ((Qc (cell k) : ℝ) - (pc (cell k) : ℝ))| ≤ 2 := by
      rw [abs_mul, abs_two]
      linarith [abs_sgn_le ((Qc (cell k) : ℝ) - (pc (cell k) : ℝ))]
    have h0 := (Wat_mem (Tm (cell k)) hκ (pc (cell k)) (Qc (cell k)) PA k).1
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 h0) (ι_nonneg s k)
  · show _ ≤ ι s k * ((Wat (Tm (cell k)) κ (pc (cell k)) (Qc (cell k)) k).denote PA *
      (2 * sgn ((Qc (cell k) : ℝ) - (pc (cell k) : ℝ)) *
        ((Tm (cell k)).Ym k - (Tm (cell k)).forecast PA k)))
    by_cases hs : s k = true
    · rw [ι_of_true hs, hy k hs, hsw_at hθ (hd (cell k)),
        den_Wat (Tm (cell k)) κ (pc (cell k)) (Qc (cell k)) PA k]
      have := attain_core (p := (pc (cell k) : ℝ)) (Q := (Qc (cell k) : ℝ))
        (X := (Tm (cell k)).forecast PA k) (y := y k) (θ := θ) (κ := (κ : ℝ))
        (by exact_mod_cast hκ) hθ.le
      linarith
    · have hs' : s k = false := by simpa using hs
      rw [ι_of_false hs']
      simp

/-! ## Exploration -/

theorem lk_le_two {p Q X : ℝ} (hQ : 0 ≤ Q ∧ Q ≤ 1) (hX : 0 ≤ X ∧ X ≤ 1) : lk p Q X ≤ 2 := by
  rw [lk_eq_ite]
  split_ifs
  · have : |X - Q| ≤ 1 := abs_le.2 ⟨by linarith [hQ.2, hX.1], by linarith [hQ.1, hX.2]⟩
    linarith
  · norm_num

/-- On an occasion whose guard holds with tolerance `τ` and whose move, where she moved, is at
least `g`, the leakage is at most `2 τ / g`. -/
theorem lk_le_guard {p Q X τ g : ℝ} (hg : 0 < g) (hd : p ≠ Q → g ≤ |Q - p|)
    (hτ : leak (Q - p) (X - Q) ≤ τ) : lk p Q X ≤ 2 * τ / g := by
  have hl0 := leak_nonneg (Q - p) (X - Q)
  by_cases h : p = Q
  · subst h
    rw [lk_self]
    exact div_nonneg (by linarith) hg.le
  · rw [le_div_iff₀ hg]
    have h1 := lk_mul_abs p Q X
    have h2 := mul_le_mul_of_nonneg_left (hd h) (lk_nonneg p Q X)
    linarith

/-- A sum over occasions split by an indicator: at most `L` on the marked occasions, at most
`g k` on the others. -/
theorem explore_split (x : ℕ → Bool) (l g : ℕ → ℝ) {L : ℝ} (hg0 : ∀ k, 0 ≤ g k)
    (hL : ∀ k, x k = true → l k ≤ L) (hg : ∀ k, x k = false → l k ≤ g k) (n : ℕ) :
    ∑ k ∈ Finset.range n, l k ≤ L * cnt x n + ∑ k ∈ Finset.range n, g k := by
  unfold cnt M
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  cases hx : x k with
  | true =>
    rw [ι_of_true hx]
    linarith [hL k hx, hg0 k]
  | false =>
    rw [ι_of_false hx]
    linarith [hg k hx]

/-- **The leakage with exploration.**  Occasions marked `x` are exploration occasions, on which
nothing is asked of his conduct; on the others the guard holds with tolerance `τ k`.  Her
moves, where she moves, are at least `g`.  The total leakage is at most twice the number of
exploration occasions plus the guarded term. -/
theorem leakage_explore (x : ℕ → Bool) (p Q X τ : ℕ → ℝ) {g : ℝ} (hg : 0 < g)
    (hQ : ∀ k, 0 ≤ Q k ∧ Q k ≤ 1) (hX : ∀ k, 0 ≤ X k ∧ X k ≤ 1)
    (hd : ∀ k, p k ≠ Q k → g ≤ |Q k - p k|) (hτ : ∀ k, 0 ≤ τ k)
    (hguard : ∀ k, x k = false → leak (Q k - p k) (X k - Q k) ≤ τ k) (n : ℕ) :
    ∑ k ∈ Finset.range n, lk (p k) (Q k) (X k) ≤
      2 * cnt x n + ∑ k ∈ Finset.range n, 2 * τ k / g :=
  explore_split x (fun k => lk (p k) (Q k) (X k)) (fun k => 2 * τ k / g)
    (fun k => div_nonneg (by linarith [hτ k]) hg.le)
    (fun k _ => lk_le_two (hQ k) (hX k))
    (fun k hx => lk_le_guard hg (hd k) (hguard k hx)) n

/-! ## On a record that his prices feed -/

/-- **Soundness along a coupled run.**  Families `Tm`, weights `W`, sampled occasions `s` and
cells `cell`, each a function of the deductive process; a family `R` of traders that read the
process causally and list every weighted account trader; an initial stage and a causal record
rule `E`.  If every process generated by the rule from the market's own prices settles the
families, realises the cells and keeps the weights in `[0, 1]`, there is such a process, and
along it the conclusion of `leakage_sound` holds for his market `marketOf R DP`. -/
theorem sound_on_coupled_run {A : Type*} [Fintype A] [DecidableEq A]
    (Tm : DeductiveProcess → A → TBet) (W : DeductiveProcess → A → ℕ → EF)
    (hW : ∀ DP c k, (W DP c k).rank ≤ (Tm DP c).d k)
    (R : ℕ → DeductiveProcess → Trader) (hR : Causal R)
    (hlist : ∀ DP c up j ε, ∃ i,
      R i DP = (wacct ((Tm DP c).acct up j) (W DP c) (hW DP c)).trader ε)
    (D₀ : Finset Sentence) (E : ℕ → (ℕ → Finset Sentence) → Valuation → Finset Sentence)
    (hE : ∀ (n : ℕ) (D D' : ℕ → Finset Sentence), (∀ m ≤ n, D m = D' m) → E n D = E n D')
    (s : DeductiveProcess → ℕ → Bool) (cell : DeductiveProcess → ℕ → A)
    (hset : ∀ DP : DeductiveProcess, DP.D 0 = D₀ →
      (∀ n, DP.D (n + 1) = DP.D n ∪ E n DP.D (marketOf R DP n)) →
      (∀ c, (Tm DP c).Hyp (marketOf R DP) DP) ∧
        (∀ c k, (Tm DP c).r k = true ↔ (s DP k = true ∧ cell DP k = c)) ∧
        ∀ c k, 0 ≤ (W DP c k).denote (marketOf R DP) ∧
          (W DP c k).denote (marketOf R DP) ≤ 1)
    (pc Qc tc : A → ℝ) :
    ∃ DP : DeductiveProcess, DP.D 0 = D₀ ∧
      (∀ n, DP.D (n + 1) = DP.D n ∪ E n DP.D (marketOf R DP n)) ∧
      SubLin
        (fun k => ι (s DP) k *
          (|hsw (pc (cell DP k)) (Qc (cell DP k)) (tc (cell DP k))| *
            (W DP (cell DP k) k).denote (marketOf R DP)))
        (fun k => ι (s DP) k *
            (-((W DP (cell DP k) k).denote (marketOf R DP) *
                hsw (pc (cell DP k)) (Qc (cell DP k)) (tc (cell DP k))) *
              ((Tm DP (cell DP k)).Ym k - tc (cell DP k))) -
          ι (s DP) k * ((W DP (cell DP k) k).denote (marketOf R DP) *
            lk (pc (cell DP k)) (Qc (cell DP k))
              ((Tm DP (cell DP k)).forecast (marketOf R DP) k))) := by
  obtain ⟨DP, h0, hrun, hne⟩ := exists_coupled_run hR D₀ E hE
  obtain ⟨hyp, hr, hw⟩ := hset DP h0 hrun
  refine ⟨DP, h0, hrun, leakage_sound (Tm DP) hr hyp (W DP) (hW DP) hw
    (fun c up j _ ε _ _ => ?_) pc Qc tc (fun k => (Tm DP (cell DP k)).Ym k) (fun _ _ => rfl)⟩
  obtain ⟨i, hi⟩ := hlist DP c up j ε
  rw [← hi]
  exact hne i

/-! ## Witnesses -/

namespace LkWit

/-- The weight of the witness: the attaining selection at `κ = 1/4` for her price going from
`0` to `3/4`. -/
def W (_ : Unit) (k : ℕ) : EF := Wat Wit1.T (1 / 4) 0 (3 / 4) k

theorem hW (c : Unit) (k : ℕ) : (W c k).rank ≤ Wit1.T.d k := rank_Wat Wit1.T (1 / 4) 0 (3 / 4) k

theorem hw (c : Unit) (k : ℕ) :
    0 ≤ (W c k).denote Wit.market ∧ (W c k).denote Wit.market ≤ 1 :=
  Wat_mem Wit1.T (by norm_num) 0 (3 / 4) Wit.market k

theorem hne (c : Unit) (up : Bool) :
    WNoExploit Wit1.T (W c) (hW c) Wit.market Wit.process up :=
  WWit.ne_w true (W c) (hW c) (hw c) up

/-- From occasion `1` on his forecast is `1/2`, so her move from `0` to `3/4` has leakage
`1/2`. -/
theorem leak_half {k : ℕ} (hk : 1 ≤ k) :
    lk (0 : ℝ) (3 / 4) (Wit1.T.forecast Wit.market k) = 1 / 2 := by
  have e : Wit1.T.forecast Wit.market k = 1 / 2 := WWit.fT hk
  rw [e, lk_up (by norm_num), max_eq_right (by norm_num)]
  norm_num

/-- **The hypothesis package of `leakage_sound` is inhabited**: one cell, her price from `0` to
`3/4`, the odds `1/2`, the weight `W`. -/
theorem sound :
    SubLin
      (fun k => ι Wit.sP k * (|hsw (0 : ℝ) (3 / 4) (1 / 2)| * (W () k).denote Wit.market))
      (fun k => ι Wit.sP k *
          (-((W () k).denote Wit.market * hsw (0 : ℝ) (3 / 4) (1 / 2)) *
            (Wit1.T.Ym k - 1 / 2)) -
        ι Wit.sP k * ((W () k).denote Wit.market *
          lk (0 : ℝ) (3 / 4) (Wit1.T.forecast Wit.market k))) :=
  leakage_sound (A := Unit) (fun _ => Wit1.T) (PA := Wit.market) (DPA := Wit.process)
    (s := Wit.sP) (cell := fun _ => ())
    (fun _ _ => ⟨fun h => ⟨h, Subsingleton.elim _ _⟩, fun h => h.1⟩)
    (fun _ => Wit1.hT) W hW hw hne (fun _ => 0) (fun _ => 3 / 4) (fun _ => 1 / 2)
    (fun k => Wit1.T.Ym k) (fun _ _ => rfl)

/-- **The hypothesis package of `leakage_attained` is inhabited**: one cell, her price from `0`
to `3/4`, `κ = 1/4`, `θ = 1/4`. -/
theorem attained :
    SubLin
      (fun k => ι Wit.sP k * (2 * (W () k).denote Wit.market))
      (fun k => ι Wit.sP k *
          (lk (((0 : ℚ) : ℝ)) (((3 / 4 : ℚ) : ℝ)) (Wit1.T.forecast Wit.market k) -
            2 * (1 / 4 : ℝ) - (((1 / 4 : ℚ) : ℝ)) / 2) -
        ι Wit.sP k *
          (-((W () k).denote Wit.market *
              hsw (((0 : ℚ) : ℝ)) (((3 / 4 : ℚ) : ℝ))
                (tat (((0 : ℚ) : ℝ)) (((3 / 4 : ℚ) : ℝ)) (1 / 4))) *
            (Wit1.T.Ym k - tat (((0 : ℚ) : ℝ)) (((3 / 4 : ℚ) : ℝ)) (1 / 4)))) :=
  leakage_attained (A := Unit) (fun _ => Wit1.T) (PA := Wit.market) (DPA := Wit.process)
    (s := Wit.sP) (cell := fun _ => ())
    (fun _ _ => ⟨fun h => ⟨h, Subsingleton.elim _ _⟩, fun h => h.1⟩)
    (fun _ => Wit1.hT) (fun _ => 0) (fun _ => 3 / 4) (κ := 1 / 4) (by norm_num)
    (θ := 1 / 4) (by norm_num)
    (fun _ _ => by
      push_cast
      rw [abs_of_pos (by norm_num)]
      norm_num)
    hne (fun k => Wit1.T.Ym k) (fun _ _ => rfl)

/-- **The hypothesis package of `leakage_explore` is inhabited**: every third occasion is an
exploration occasion, on which her price goes from `0` to `1` against his `1/2`; on the others
she does not move. -/
theorem explore (n : ℕ) :
    ∑ k ∈ Finset.range n,
        lk (0 : ℝ) (if k % 3 = 0 then 1 else 0) (1 / 2) ≤
      2 * cnt (fun k => decide (k % 3 = 0)) n + ∑ _k ∈ Finset.range n, 2 * (0 : ℝ) / 1 :=
  leakage_explore (fun k => decide (k % 3 = 0)) (fun _ => 0)
    (fun k => if k % 3 = 0 then 1 else 0) (fun _ => 1 / 2) (fun _ => 0) (g := 1) one_pos
    (fun k => by split_ifs <;> norm_num) (fun _ => by norm_num)
    (fun k hk => by
      split_ifs at hk ⊢ with h
      · norm_num
      · exact absurd rfl hk)
    (fun _ => le_refl _)
    (fun k hk => by
      have h : ¬ k % 3 = 0 := by simpa using hk
      rw [if_neg h]
      unfold leak
      simp) n

end LkWit

namespace RunWit

/-- An enumeration of sides, accounts and stake fractions. -/
noncomputable def enum : ℕ → Bool × ℕ × ℚ :=
  Classical.choose (exists_surjective_nat (Bool × ℕ × ℚ))

theorem enum_surj : Function.Surjective enum :=
  Classical.choose_spec (exists_surjective_nat (Bool × ℕ × ℚ))

/-- The weight of the witness: the constant `1`. -/
def W (_ : DeductiveProcess) (_ : Unit) (_ : ℕ) : EF := EF.const 1

theorem hW (DP : DeductiveProcess) (c : Unit) (k : ℕ) : (W DP c k).rank ≤ Wit1.T.d k :=
  rk_const _ _

/-- The family of traders: the weighted account traders of the witness family, whatever the
process. -/
noncomputable def R (i : ℕ) (DP : DeductiveProcess) : Trader :=
  (wacct (Wit1.T.acct (enum i).1 (enum i).2.1) (W DP ()) (hW DP ())).trader (enum i).2.2

theorem R_causal : Causal R := fun _ _ _ _ _ => rfl

/-- The record rule of the witness: it writes the next stage of the witness's record, whatever
the prices. -/
def rule (n : ℕ) (_ : ℕ → Finset Sentence) (_ : Valuation) : Finset Sentence :=
  Wit.process.D (n + 1)

theorem stages {DP : DeductiveProcess} (h0 : DP.D 0 = Wit.process.D 0)
    (h : ∀ n, DP.D (n + 1) = DP.D n ∪ rule n DP.D (marketOf R DP n)) :
    ∀ n, DP.D n = Wit.process.D n := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
      rw [h n, ih]
      exact Finset.union_eq_right.2 (Wit.process.mono n)

/-- **The hypothesis package of `sound_on_coupled_run` is inhabited**, and its conclusion on
the witness. -/
theorem holds :
    ∃ DP : DeductiveProcess, DP.D 0 = Wit.process.D 0 ∧
      (∀ n, DP.D (n + 1) = DP.D n ∪ rule n DP.D (marketOf R DP n)) ∧
      SubLin
        (fun k => ι Wit.sP k *
          (|hsw (0 : ℝ) (3 / 4) (1 / 2)| * (W DP () k).denote (marketOf R DP)))
        (fun k => ι Wit.sP k *
            (-((W DP () k).denote (marketOf R DP) * hsw (0 : ℝ) (3 / 4) (1 / 2)) *
              (Wit1.T.Ym k - 1 / 2)) -
          ι Wit.sP k * ((W DP () k).denote (marketOf R DP) *
            lk (0 : ℝ) (3 / 4) (Wit1.T.forecast (marketOf R DP) k))) :=
  sound_on_coupled_run (A := Unit) (fun _ _ => Wit1.T) W hW R R_causal
    (fun DP _ up j ε => by
      obtain ⟨i, hi⟩ := enum_surj (up, j, ε)
      refine ⟨i, ?_⟩
      unfold R
      rw [hi])
    (Wit.process.D 0) rule (fun _ _ _ _ => rfl) (fun _ => Wit.sP) (fun _ _ => ())
    (fun DP h0 h => by
      have hD := stages h0 h
      refine ⟨fun _ => ?_, fun _ _ => ⟨fun hh => ⟨hh, Subsingleton.elim _ _⟩, fun hh => hh.1⟩,
        fun _ _ => ?_⟩
      · exact
          { floor_summable := Wit1.hT.floor_summable
            price_nonneg := fun _ =>
              ⟨(marketOf_range R DP _ _).1, fun _ _ => (marketOf_range R DP _ _).1⟩
            settled := fun k v hv => Wit1.hT.settled k v (hD _ ▸ hv)
            consistent := fun n => by
              obtain ⟨v, hv⟩ := Wit1.hT.consistent n
              exact ⟨v, (hD n).symm ▸ hv⟩ }
      · show 0 ≤ (EF.const 1).denote (marketOf R DP) ∧ (EF.const 1).denote (marketOf R DP) ≤ 1
        rw [d_const]
        norm_num)
    (fun _ => 0) (fun _ => 3 / 4) (fun _ => 1 / 2)

end RunWit

end Workspace.Deference.Contrib.LeakageHarm

#print axioms Workspace.Deference.Contrib.LeakageHarm.sgn
#print axioms Workspace.Deference.Contrib.LeakageHarm.sgn_of_pos
#print axioms Workspace.Deference.Contrib.LeakageHarm.sgn_of_neg
#print axioms Workspace.Deference.Contrib.LeakageHarm.sgn_zero
#print axioms Workspace.Deference.Contrib.LeakageHarm.sgn_neg
#print axioms Workspace.Deference.Contrib.LeakageHarm.abs_sgn_le
#print axioms Workspace.Deference.Contrib.LeakageHarm.hsw
#print axioms Workspace.Deference.Contrib.LeakageHarm.hsw_swap
#print axioms Workspace.Deference.Contrib.LeakageHarm.hsw_self
#print axioms Workspace.Deference.Contrib.LeakageHarm.hsw_refl
#print axioms Workspace.Deference.Contrib.LeakageHarm.hsw_up
#print axioms Workspace.Deference.Contrib.LeakageHarm.hsw_mid
#print axioms Workspace.Deference.Contrib.LeakageHarm.dval
#print axioms Workspace.Deference.Contrib.LeakageHarm.dval_refl
#print axioms Workspace.Deference.Contrib.LeakageHarm.lk
#print axioms Workspace.Deference.Contrib.LeakageHarm.lk_nonneg
#print axioms Workspace.Deference.Contrib.LeakageHarm.lk_up
#print axioms Workspace.Deference.Contrib.LeakageHarm.lk_down
#print axioms Workspace.Deference.Contrib.LeakageHarm.lk_self
#print axioms Workspace.Deference.Contrib.LeakageHarm.lk_refl
#print axioms Workspace.Deference.Contrib.LeakageHarm.lk_eq_ite
#print axioms Workspace.Deference.Contrib.LeakageHarm.dval_ge_up
#print axioms Workspace.Deference.Contrib.LeakageHarm.dval_ge
#print axioms Workspace.Deference.Contrib.LeakageHarm.dval_approach_up
#print axioms Workspace.Deference.Contrib.LeakageHarm.dval_approach
#print axioms Workspace.Deference.Contrib.LeakageHarm.dval_neg_iff
#print axioms Workspace.Deference.Contrib.LeakageHarm.dval_guard_up
#print axioms Workspace.Deference.Contrib.LeakageHarm.dval_guard
#print axioms Workspace.Deference.Contrib.LeakageHarm.lk_mul_abs
#print axioms Workspace.Deference.Contrib.LeakageHarm.wcell
#print axioms Workspace.Deference.Contrib.LeakageHarm.his_wresid
#print axioms Workspace.Deference.Contrib.LeakageHarm.leakage_sound
#print axioms Workspace.Deference.Contrib.LeakageHarm.exists_market_weighted
#print axioms Workspace.Deference.Contrib.LeakageHarm.tat
#print axioms Workspace.Deference.Contrib.LeakageHarm.Wat
#print axioms Workspace.Deference.Contrib.LeakageHarm.rank_Wat
#print axioms Workspace.Deference.Contrib.LeakageHarm.den_Wat
#print axioms Workspace.Deference.Contrib.LeakageHarm.Wat_mem
#print axioms Workspace.Deference.Contrib.LeakageHarm.pw_core
#print axioms Workspace.Deference.Contrib.LeakageHarm.hsw_at
#print axioms Workspace.Deference.Contrib.LeakageHarm.attain_core
#print axioms Workspace.Deference.Contrib.LeakageHarm.leakage_attained
#print axioms Workspace.Deference.Contrib.LeakageHarm.lk_le_two
#print axioms Workspace.Deference.Contrib.LeakageHarm.lk_le_guard
#print axioms Workspace.Deference.Contrib.LeakageHarm.explore_split
#print axioms Workspace.Deference.Contrib.LeakageHarm.leakage_explore
#print axioms Workspace.Deference.Contrib.LeakageHarm.sound_on_coupled_run
#print axioms Workspace.Deference.Contrib.LeakageHarm.LkWit.W
#print axioms Workspace.Deference.Contrib.LeakageHarm.LkWit.hW
#print axioms Workspace.Deference.Contrib.LeakageHarm.LkWit.hw
#print axioms Workspace.Deference.Contrib.LeakageHarm.LkWit.hne
#print axioms Workspace.Deference.Contrib.LeakageHarm.LkWit.leak_half
#print axioms Workspace.Deference.Contrib.LeakageHarm.LkWit.sound
#print axioms Workspace.Deference.Contrib.LeakageHarm.LkWit.attained
#print axioms Workspace.Deference.Contrib.LeakageHarm.LkWit.explore
#print axioms Workspace.Deference.Contrib.LeakageHarm.RunWit.enum
#print axioms Workspace.Deference.Contrib.LeakageHarm.RunWit.enum_surj
#print axioms Workspace.Deference.Contrib.LeakageHarm.RunWit.W
#print axioms Workspace.Deference.Contrib.LeakageHarm.RunWit.hW
#print axioms Workspace.Deference.Contrib.LeakageHarm.RunWit.R
#print axioms Workspace.Deference.Contrib.LeakageHarm.RunWit.R_causal
#print axioms Workspace.Deference.Contrib.LeakageHarm.RunWit.rule
#print axioms Workspace.Deference.Contrib.LeakageHarm.RunWit.stages
#print axioms Workspace.Deference.Contrib.LeakageHarm.RunWit.holds
