/-
# The window of his conduct, and her act against her own book

Round `prompts/2027-01-02-conduct-window-and-her-act/`.  The statement, with what it rests on and
what it does not give, is
`projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/STATEMENT.md`.
It adds to `OnePriceAcrossBooks.lean` and changes no declaration of it.

**The window** (`reday`, `reday_a`, `reday_b`, `one_price_window`).  `reday T d` is the family
`T` with its prices read on the days `d`.  `one_price_window` is `one_price` for one family of
her market read on two sequences of days `b k ≤ a k`: the first reading of occasion `k` is her
price on day `b k`, the second her price on day `a k`.  The two sequences are parameters; each
is strictly increasing in the occasion, and the claim of occasion `k` settles by day
`a (k + lag + 1)`.

**Her overshoot is bounded by the leakage** (`resid_lower`, `against_le`, `against_subLin`).
With nothing assumed of her: the stake's loss at her recorded price, less the leakage, is at
most a constant plus any positive multiple of the stake's mass.  At one occasion a stake
against her move, of size at most `Mc` times the witness stake, earns at her price at most what
it earns at his plus `Mc` times the leakage; and if that stake is a function of the cell, its
profit at her recorded prices less `Mc` times the leakage is at most a constant plus any
positive multiple of its mass.

**Her act** (`spread`, `gap`, `le_gap`, `gap_nonneg`, `stake_nonneg`, `stake_nonpos`,
`stake_mul_ge`, `switch_not_worse`).  A finite type `B` of acts; her prices of "this is the act
I should take" before (`Jm`) and after (`Jh`) his conduct; the act she takes `c`; an act `b`
her earlier prices rank first; the settled values `v` of those sentences.  The stake is her
move in the spread between the act taken and the act ranked first before, over `δ`, cut to
`[-1, 1]`.  If no account trader of any cell exploits his market, the stake-weighted settled
spread is at least minus the stake-weighted gap by her own prices, minus the leakage, minus a
constant and any positive multiple of the stake's mass.

**Witnesses** (`WinWit`, `AgainstWit`, `ActWit`).  `WinWit.holds`: the hypothesis package of
`one_price_window` with the second reading on day `2 k + 1` and the first on day `2 k`, her
market one that no witness trader exploits (`exists_her_side`), his the market of
`CalledOffLearner.Wit`.  `AgainstWit.holds`: `against_subLin` on that market with one cell, the
stake `1` and the opposite stake `-1`.  `ActWit.holds`: `switch_not_worse` on that market with
two acts, her spread moving by `1/2 = δ` at every occasion, so the stake is `1`.

Not here: the guard as a condition on his menu, the rule for a day on which no conduct passes,
that a cell he prices below the floor occurs finitely often, and the bound of the gap on a live
cell (on paper, the round's `QUESTIONS.md`); a market for him on a record that her prices feed;
a movement of her price in `WinWit` (her market there is given by an existence theorem).

Names are provisional (`AGENTS.md` standard 6).
-/
import Workspace.Deference.Contrib.OnePriceAcrossBooks

namespace Workspace.Deference.Contrib.ConductWindow

open LogicalInduction
open Workspace.Deference.Contrib.DesignTheorem (M M_nonneg)
open Workspace.Deference.Contrib.DesignExploration
open Workspace.Deference.Contrib.CalledOffBet
open Workspace.Deference.Contrib.CalledOffLearner
open Workspace.Deference.Contrib.InductorUseful
open Workspace.Deference.Contrib.WeightedBet
open Workspace.Deference.Contrib.OnePriceAcrossBooks

/-! ## The window -/

/-- The family `T` with its prices read on the days `d`. -/
def reday (T : TBet) (d : ℕ → ℕ) (hd : StrictMono d) : TBet :=
  { T with d := d, d_strictMono := hd }

/-- The joint price of a threshold and the condition, for the re-dated family, is the price of
the same sentence on day `d k`. -/
theorem reday_a (T : TBet) (d : ℕ → ℕ) (hd : StrictMono d) (P : History) (k t : ℕ) :
    (reday T d hd).a P k t = P (d k) (T.φ k t ⋏ T.ψ k) := rfl

/-- The condition's price, for the re-dated family, is its price on day `d k`. -/
theorem reday_b (T : TBet) (d : ℕ → ℕ) (hd : StrictMono d) (P : History) (k : ℕ) :
    (reday T d hd).b P k = P (d k) (T.ψ k) := rfl

/-- **The transfer bound with the two reading days as parameters.**  One family `T₀` of her
market, read on the days `a` (the second reading) and `b` (the first), `b k ≤ a k`.  The
hypotheses and the conclusion are those of `one_price` for the two re-dated families. -/
theorem one_price_window {A : Type*} [Fintype A] [DecidableEq A] (T₀ : TBet) {a b : ℕ → ℕ}
    (ha : StrictMono a) (hb : StrictMono b) (hba : ∀ k, b k ≤ a k) {δ : ℚ} {P : History}
    {DP : DeductiveProcess} (Tm : A → TBet) {PA : History} {DPA : DeductiveProcess}
    {s : ℕ → Bool} {cell : ℕ → A}
    (h : (reday T₀ a ha).Hyp P DP) (hδ : 0 < δ)
    (hnp : ∀ up, WNoExploit (reday T₀ a ha) (Wp (reday T₀ a ha) (reday T₀ b hb) δ)
      (rank_Wp (reday T₀ a ha) (reday T₀ b hb) δ hba) P DP up)
    (hnm : ∀ up, WNoExploit (reday T₀ a ha) (Wm (reday T₀ a ha) (reday T₀ b hb) δ)
      (rank_Wm (reday T₀ a ha) (reday T₀ b hb) δ hba) P DP up)
    (hs : ∀ k, T₀.r k = s k)
    (hr : ∀ c k, (Tm c).r k = true ↔ (s k = true ∧ cell k = c))
    (hyp : ∀ c, (Tm c).Hyp PA DPA)
    (hne : ∀ c (up : Bool) j, j < (Tm c).lag + 1 → ∀ ε : ℚ, 0 < ε → ε ≤ 1 / 6 →
      ¬ (((Tm c).acct up j).trader ε).Exploits PA DPA)
    (st : A → ℝ) (Qh : ℕ → ℝ) (hQh : ∀ k, 0 ≤ Qh k ∧ Qh k ≤ 1)
    (hy : ∀ k, s k = true → (Tm (cell k)).Ym k = T₀.Ym k) :
    SubLin (fun k => ι s k *
        (|st (cell k)| + |aex (reday T₀ a ha) (reday T₀ b hb) δ P k|))
      (fun k => ι s k * (|st (cell k)| * |(Tm (cell k)).forecast PA k - Qh k|) -
        2 * (ι s k * leak (st (cell k)) ((Tm (cell k)).forecast PA k - Qh k)) -
        ι s k * mis (reday T₀ a ha) (reday T₀ b hb) δ P (fun k => st (cell k)) Qh k) :=
  one_price (T := reday T₀ a ha) (Tb := reday T₀ b hb) Tm h hba hδ hnp hnm hs hr hyp hne st Qh
    hQh hy

/-! ## Her overshoot is bounded by the leakage -/

/-- **With nothing assumed of her.**  In the setting of `one_price_any_principal`: the stake's
loss at her recorded price, `st * (Qh - y)`, less the leakage, is at most a constant plus any
positive multiple of the stake's mass. -/
theorem resid_lower {A : Type*} [Fintype A] [DecidableEq A] (Tm : A → TBet)
    {PA : History} {DPA : DeductiveProcess} {s : ℕ → Bool} {cell : ℕ → A}
    (hr : ∀ c k, (Tm c).r k = true ↔ (s k = true ∧ cell k = c))
    (hyp : ∀ c, (Tm c).Hyp PA DPA)
    (hne : ∀ c (up : Bool) j, j < (Tm c).lag + 1 → ∀ ε : ℚ, 0 < ε → ε ≤ 1 / 6 →
      ¬ (((Tm c).acct up j).trader ε).Exploits PA DPA)
    (st : A → ℝ) (Qh y : ℕ → ℝ) (hy : ∀ k, s k = true → (Tm (cell k)).Ym k = y k) :
    SubLin (fun k => ι s k * |st (cell k)|)
      (fun k => ι s k * (st (cell k) * (Qh k - y k)) -
        ι s k * leak (st (cell k)) ((Tm (cell k)).forecast PA k - Qh k)) := by
  refine (his_resid Tm hr hyp hne st).2.mono fun k => ?_
  by_cases hs : s k = true
  · rw [ι_of_true hs, hy k hs]
    have hl : -(st (cell k) * ((Tm (cell k)).forecast PA k - Qh k)) ≤
        leak (st (cell k)) ((Tm (cell k)).forecast PA k - Qh k) := le_max_right _ _
    nlinarith
  · have hs' : s k = false := by simpa using hs
    rw [ι_of_false hs']
    simp

/-- **A bet against her move earns at her price at most what it earns at his, plus the
leakage.**  One occasion: a stake `s` of sign opposite to the witness stake `a` and of size at
most `Mc * |a|`. -/
theorem against_le {s a y Q X Mc : ℝ} (hMc : 0 ≤ Mc) (hs : |s| ≤ Mc * |a|)
    (hsa : s * a ≤ 0) : s * (y - Q) ≤ s * (y - X) + Mc * leak a (X - Q) := by
  have hl0 := leak_nonneg a (X - Q)
  have hl1 : -(a * (X - Q)) ≤ leak a (X - Q) := le_max_right _ _
  have hM0 := mul_nonneg hMc hl0
  have key : s * (X - Q) ≤ Mc * leak a (X - Q) := by
    rcases le_total 0 a with ha | ha
    · have hs0 : s ≤ 0 := by
        by_contra hn
        have hc : 0 < s := not_le.1 hn
        have ha0 : a ≤ 0 := by
          by_contra hn'
          have hc' : 0 < a := not_le.1 hn'
          have := mul_pos hc hc'
          linarith
        have ha' : a = 0 := le_antisymm ha0 ha
        rw [ha', abs_zero, mul_zero] at hs
        have := abs_nonneg s
        have := le_abs_self s
        linarith
      rw [abs_of_nonpos hs0, abs_of_nonneg ha] at hs
      rcases le_total 0 (X - Q) with he | he
      · have := mul_nonneg (by linarith : (0 : ℝ) ≤ -s) he
        linarith
      · have h1 := mul_le_mul_of_nonneg_right hs (by linarith : (0 : ℝ) ≤ -(X - Q))
        have h2 := mul_le_mul_of_nonneg_left hl1 hMc
        nlinarith
    · have hs0 : 0 ≤ s := by
        by_contra hn
        have hc : s < 0 := not_le.1 hn
        have ha0 : 0 ≤ a := by
          by_contra hn'
          have hc' : a < 0 := not_le.1 hn'
          have := mul_pos_of_neg_of_neg hc hc'
          linarith
        have ha' : a = 0 := le_antisymm ha ha0
        rw [ha', abs_zero, mul_zero] at hs
        have := abs_nonneg s
        have := neg_abs_le s
        linarith
      rw [abs_of_nonneg hs0, abs_of_nonpos ha] at hs
      rcases le_total 0 (X - Q) with he | he
      · have h1 := mul_le_mul_of_nonneg_right hs he
        have h2 := mul_le_mul_of_nonneg_left hl1 hMc
        nlinarith
      · have := mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ -(X - Q))
        linarith
  linarith

/-- **No bettor his market can read profits by betting against her moves, beyond the
leakage.**  In the setting of `one_price_any_principal`, with a second stake `sc` per cell, of
sign opposite to `st` and of size at most `Mc * |st|`: its profit at her recorded price, less
`Mc` times the leakage, is at most a constant plus any positive multiple of its own mass.
Nothing is assumed of her. -/
theorem against_subLin {A : Type*} [Fintype A] [DecidableEq A] (Tm : A → TBet)
    {PA : History} {DPA : DeductiveProcess} {s : ℕ → Bool} {cell : ℕ → A}
    (hr : ∀ c k, (Tm c).r k = true ↔ (s k = true ∧ cell k = c))
    (hyp : ∀ c, (Tm c).Hyp PA DPA)
    (hne : ∀ c (up : Bool) j, j < (Tm c).lag + 1 → ∀ ε : ℚ, 0 < ε → ε ≤ 1 / 6 →
      ¬ (((Tm c).acct up j).trader ε).Exploits PA DPA)
    (st sc : A → ℝ) {Mc : ℝ} (hMc : 0 ≤ Mc) (hs : ∀ c, |sc c| ≤ Mc * |st c|)
    (hsa : ∀ c, sc c * st c ≤ 0)
    (Qh y : ℕ → ℝ) (hy : ∀ k, s k = true → (Tm (cell k)).Ym k = y k) :
    SubLin (fun k => ι s k * |sc (cell k)|)
      (fun k => ι s k * (sc (cell k) * (y k - Qh k)) -
        Mc * (ι s k * leak (st (cell k)) ((Tm (cell k)).forecast PA k - Qh k))) := by
  refine (his_resid Tm hr hyp hne sc).1.mono fun k => ?_
  by_cases hsk : s k = true
  · rw [ι_of_true hsk, hy k hsk]
    have := against_le (y := y k) (Q := Qh k) (X := (Tm (cell k)).forecast PA k) hMc
      (hs (cell k)) (hsa (cell k))
    linarith
  · have hs' : s k = false := by simpa using hsk
    rw [ι_of_false hs']
    simp

/-! ## Her act -/

section Act

variable {B : Type*} [Fintype B]

/-- The spread of a price list between two acts. -/
def spread (J : B → ℝ) (c b : B) : ℝ := J c - J b

/-- **The gap by her own prices**: how far the act `c` lies below the act her prices rank
first. -/
noncomputable def gap (J : B → ℝ) (c : B) : ℝ := (⨆ a, J a) - J c

theorem le_gap (J : B → ℝ) (a c : B) : J a - J c ≤ gap J c := by
  unfold gap
  have := le_ciSup (Set.finite_range J).bddAbove a
  linarith

theorem gap_nonneg (J : B → ℝ) (c : B) : 0 ≤ gap J c := by
  have := le_gap J c c
  linarith

end Act

theorem stake_nonneg {δ d : ℝ} (hδ : 0 < δ) (hd : 0 ≤ d) : 0 ≤ stake δ d := by
  unfold stake
  rw [pw_of_nonpos (by linarith : -d ≤ 0), sub_zero]
  exact pw_nonneg hδ d

theorem stake_nonpos {δ d : ℝ} (hδ : 0 < δ) (hd : d ≤ 0) : stake δ d ≤ 0 := by
  unfold stake
  rw [pw_of_nonpos hd, zero_sub]
  have := pw_nonneg hδ (-d)
  linarith

/-- With the earlier spread at most `0` and the later one at least `-g`, the stake on the move
times the later spread is at least minus its size times `g`. -/
theorem stake_mul_ge {δ p Q g : ℝ} (hδ : 0 < δ) (hp : p ≤ 0) (hQ : -g ≤ Q) (hg : 0 ≤ g) :
    -(|stake δ (Q - p)| * g) ≤ stake δ (Q - p) * Q := by
  rcases le_total 0 (Q - p) with h | h
  · have h0 := stake_nonneg hδ h
    rw [abs_of_nonneg h0]
    nlinarith
  · have h0 := stake_nonpos hδ h
    have hQ0 : Q ≤ 0 := by linarith
    have h1 : 0 ≤ stake δ (Q - p) * Q := mul_nonneg_of_nonpos_of_nonpos h0 hQ0
    have h2 : 0 ≤ |stake δ (Q - p)| * g := mul_nonneg (abs_nonneg _) hg
    linarith

/-- **Where his conduct changed what she does, the act she takes is not worse than the act her
earlier prices ranked first.**  Acts `B`; her prices before and after, `Jm` and `Jh`; her act
`c k`; an act `b k` her earlier prices rank first; settled values `v`.  His families per cell
forecast `(1 + spread (v k) (c k) (b k)) / 2`, and the cell's stake is her move in the spread
over `δ`, cut to `[-1, 1]`.  If no account trader of any cell exploits his market: the
stake-weighted settled spread (halved), plus the stake-weighted gap by her own prices (halved),
plus the leakage, is at least minus a constant and any positive multiple of the stake's mass.
Nothing is assumed of her. -/
theorem switch_not_worse {A : Type*} [Fintype A] [DecidableEq A] {B : Type*} [Fintype B]
    (Tm : A → TBet) {PA : History} {DPA : DeductiveProcess} {s : ℕ → Bool} {cell : ℕ → A}
    (hr : ∀ c k, (Tm c).r k = true ↔ (s k = true ∧ cell k = c))
    (hyp : ∀ c, (Tm c).Hyp PA DPA)
    (hne : ∀ c (up : Bool) j, j < (Tm c).lag + 1 → ∀ ε : ℚ, 0 < ε → ε ≤ 1 / 6 →
      ¬ (((Tm c).acct up j).trader ε).Exploits PA DPA)
    (st : A → ℝ) {δ : ℝ} (hδ : 0 < δ) (Jm Jh v : ℕ → B → ℝ) (c b : ℕ → B)
    (hb : ∀ k a, Jm k a ≤ Jm k (b k))
    (hst : ∀ k, s k = true →
      st (cell k) = stake δ (spread (Jh k) (c k) (b k) - spread (Jm k) (c k) (b k)))
    (hy : ∀ k, s k = true → (Tm (cell k)).Ym k = (1 + spread (v k) (c k) (b k)) / 2) :
    SubLin (fun k => ι s k * |st (cell k)|)
      (fun k => ι s k * (-(st (cell k) * spread (v k) (c k) (b k)) / 2 -
          |st (cell k)| * gap (Jh k) (c k) / 2) -
        ι s k * leak (st (cell k))
          ((Tm (cell k)).forecast PA k - (1 + spread (Jh k) (c k) (b k)) / 2)) := by
  refine (resid_lower Tm hr hyp hne st (fun k => (1 + spread (Jh k) (c k) (b k)) / 2)
    (fun k => (1 + spread (v k) (c k) (b k)) / 2) hy).mono fun k => ?_
  by_cases hs : s k = true
  · rw [ι_of_true hs]
    have hp : spread (Jm k) (c k) (b k) ≤ 0 := by
      have := hb k (c k)
      unfold spread
      linarith
    have hQ : -gap (Jh k) (c k) ≤ spread (Jh k) (c k) (b k) := by
      have := le_gap (Jh k) (b k) (c k)
      unfold spread
      linarith
    have hm := stake_mul_ge hδ hp hQ (gap_nonneg (Jh k) (c k))
    rw [← hst k hs] at hm
    nlinarith
  · have hs' : s k = false := by simpa using hs
    rw [ι_of_false hs']
    simp

/-! ## Witnesses -/

/-- A deductive process reveals by a later day what it revealed by an earlier one. -/
theorem D_mono (DP : DeductiveProcess) {m n : ℕ} (h : m ≤ n) : DP.D m ⊆ DP.D n := by
  induction n, h using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ n _ ih => exact ih.trans (DP.mono n)

/-- A family that settles on its own days settles when read on later days. -/
theorem hyp_reday {T : TBet} {P : History} {DP : DeductiveProcess} (h : T.Hyp P DP)
    (hP : ∀ day phi, 0 ≤ P day phi) {d : ℕ → ℕ} (hd : StrictMono d) (hle : ∀ k, T.d k ≤ d k) :
    (reday T d hd).Hyp P DP where
  floor_summable := h.floor_summable
  price_nonneg := fun _ => ⟨hP _ _, fun _ _ => hP _ _⟩
  settled := fun k v hv =>
    h.settled k v (fun χ hχ => hv χ (D_mono DP (hle (k + T.lag + 1)) hχ))
  consistent := h.consistent

namespace WinWit

/-- The day of the second reading of occasion `k`. -/
def a (k : ℕ) : ℕ := 2 * k + 1

/-- The day of the first reading of occasion `k`. -/
def b (k : ℕ) : ℕ := 2 * k

theorem ha : StrictMono a := fun m n h => by
  unfold a
  omega

theorem hb : StrictMono b := fun m n h => by
  unfold b
  omega

theorem hba : ∀ k, b k ≤ a k := fun k => by
  unfold a b
  omega

/-- The first reading is on an earlier day than the second. -/
theorem b_lt_a (k : ℕ) : b k < a k := by
  unfold a b
  omega

theorem h₀ : (reday Wit1.T a ha).Hyp Wit.market Wit.process :=
  hyp_reday Wit1.hT (fun day phi => (Wit.market_mem day phi).1) ha (fun k => by
    show k ≤ 2 * k + 1
    omega)

/-- **The hypothesis package of `one_price_window` is inhabited** with the two readings on
different days: a market for her that no witness trader exploits, and the conclusion. -/
theorem holds : ∃ P : History, (reday Wit1.T a ha).Hyp P Wit.process ∧
    SubLin (fun k => ι Wit.sP k *
        (|(1 : ℝ)| + |aex (reday Wit1.T a ha) (reday Wit1.T b hb) (1 / 2) P k|))
      (fun k => ι Wit.sP k *
          (|(1 : ℝ)| * |Wit1.T.forecast Wit.market k - Wit1.T.forecast Wit.market k|) -
        2 * (ι Wit.sP k *
          leak 1 (Wit1.T.forecast Wit.market k - Wit1.T.forecast Wit.market k)) -
        ι Wit.sP k * mis (reday Wit1.T a ha) (reday Wit1.T b hb) (1 / 2) P (fun _ => 1)
          (fun k => Wit1.T.forecast Wit.market k) k) := by
  obtain ⟨P, hP, hnp, hnm, _⟩ :=
    exists_her_side (T := reday Wit1.T a ha) (Tb := reday Wit1.T b hb) (δ := 1 / 2) h₀ hba
      (by norm_num)
  exact ⟨P, hP, one_price_window (A := Unit) Wit1.T ha hb hba (fun _ => Wit1.T)
    (PA := Wit.market) (DPA := Wit.process) (s := Wit.sP) (cell := fun _ => ())
    hP (by norm_num) hnp hnm (fun _ => rfl)
    (fun _ _ => ⟨fun h => ⟨h, Subsingleton.elim _ _⟩, fun h => h.1⟩)
    (fun _ => Wit1.hT)
    (fun _ up j hj ε hε hε' => Wit.okS.not_exploits up j hj ε hε hε')
    (fun _ => 1) (fun k => Wit1.T.forecast Wit.market k) (fun k => Wit1.hT.forecast_mem k)
    (fun _ _ => rfl)⟩

end WinWit

namespace AgainstWit

/-- **The hypothesis package of `against_subLin` is inhabited**: the market of
`CalledOffLearner.Wit` with one cell, the stake `1`, the opposite stake `-1`, and her recorded
price equal to his forecast. -/
theorem holds :
    SubLin (fun k => ι Wit.sP k * |(-1 : ℝ)|)
      (fun k => ι Wit.sP k * ((-1 : ℝ) * (Wit1.T.Ym k - Wit1.T.forecast Wit.market k)) -
        1 * (ι Wit.sP k *
          leak 1 (Wit1.T.forecast Wit.market k - Wit1.T.forecast Wit.market k))) :=
  against_subLin (A := Unit) (fun _ => Wit1.T) (PA := Wit.market) (DPA := Wit.process)
    (s := Wit.sP) (cell := fun _ => ())
    (fun _ _ => ⟨fun h => ⟨h, Subsingleton.elim _ _⟩, fun h => h.1⟩)
    (fun _ => Wit1.hT)
    (fun _ up j hj ε hε hε' => Wit.okS.not_exploits up j hj ε hε hε')
    (fun _ => 1) (fun _ => -1) (Mc := 1) (by norm_num) (fun _ => by norm_num)
    (fun _ => by norm_num)
    (fun k => Wit1.T.forecast Wit.market k) (fun k => Wit1.T.Ym k) (fun _ _ => rfl)

end AgainstWit

namespace ActWit

/-- Her prices before his conduct: both acts at `0`. -/
def Jm (_ : ℕ) (_ : Bool) : ℝ := 0

/-- Her prices after: the act `true` at `1/2`, the act `false` at `0`. -/
noncomputable def Jh (_ : ℕ) (x : Bool) : ℝ := if x = true then 1 / 2 else 0

/-- The settled values: chosen so that his family's quantity is the halved, shifted spread. -/
noncomputable def v (k : ℕ) (x : Bool) : ℝ := if x = true then 2 * Wit1.T.Ym k - 1 else 0

/-- Her spread moves by `1/2 = δ` at every occasion, so the stake is `1`. -/
theorem stake_one (k : ℕ) :
    stake (1 / 2) (spread (Jh k) true false - spread (Jm k) true false) = 1 := by
  refine stake_of_ge (by norm_num) ?_
  unfold spread Jh Jm
  norm_num

/-- **The hypothesis package of `switch_not_worse` is inhabited**, and its conclusion on the
witness. -/
theorem holds :
    SubLin (fun k => ι Wit.sP k * |(1 : ℝ)|)
      (fun k => ι Wit.sP k * (-((1 : ℝ) * spread (v k) true false) / 2 -
          |(1 : ℝ)| * gap (Jh k) true / 2) -
        ι Wit.sP k * leak 1
          (Wit1.T.forecast Wit.market k - (1 + spread (Jh k) true false) / 2)) :=
  switch_not_worse (A := Unit) (B := Bool) (fun _ => Wit1.T) (PA := Wit.market)
    (DPA := Wit.process) (s := Wit.sP) (cell := fun _ => ())
    (fun _ _ => ⟨fun h => ⟨h, Subsingleton.elim _ _⟩, fun h => h.1⟩)
    (fun _ => Wit1.hT)
    (fun _ up j hj ε hε hε' => Wit.okS.not_exploits up j hj ε hε hε')
    (fun _ => 1) (δ := 1 / 2) (by norm_num) Jm Jh v (fun _ => true) (fun _ => false)
    (fun _ _ => le_refl _)
    (fun k _ => (stake_one k).symm)
    (fun k _ => by
      unfold spread v
      simp)

end ActWit

end Workspace.Deference.Contrib.ConductWindow

#print axioms Workspace.Deference.Contrib.ConductWindow.reday
#print axioms Workspace.Deference.Contrib.ConductWindow.reday_a
#print axioms Workspace.Deference.Contrib.ConductWindow.reday_b
#print axioms Workspace.Deference.Contrib.ConductWindow.one_price_window
#print axioms Workspace.Deference.Contrib.ConductWindow.resid_lower
#print axioms Workspace.Deference.Contrib.ConductWindow.against_le
#print axioms Workspace.Deference.Contrib.ConductWindow.against_subLin
#print axioms Workspace.Deference.Contrib.ConductWindow.spread
#print axioms Workspace.Deference.Contrib.ConductWindow.gap
#print axioms Workspace.Deference.Contrib.ConductWindow.le_gap
#print axioms Workspace.Deference.Contrib.ConductWindow.gap_nonneg
#print axioms Workspace.Deference.Contrib.ConductWindow.stake_nonneg
#print axioms Workspace.Deference.Contrib.ConductWindow.stake_nonpos
#print axioms Workspace.Deference.Contrib.ConductWindow.stake_mul_ge
#print axioms Workspace.Deference.Contrib.ConductWindow.switch_not_worse
#print axioms Workspace.Deference.Contrib.ConductWindow.D_mono
#print axioms Workspace.Deference.Contrib.ConductWindow.hyp_reday
#print axioms Workspace.Deference.Contrib.ConductWindow.WinWit.a
#print axioms Workspace.Deference.Contrib.ConductWindow.WinWit.b
#print axioms Workspace.Deference.Contrib.ConductWindow.WinWit.ha
#print axioms Workspace.Deference.Contrib.ConductWindow.WinWit.hb
#print axioms Workspace.Deference.Contrib.ConductWindow.WinWit.hba
#print axioms Workspace.Deference.Contrib.ConductWindow.WinWit.b_lt_a
#print axioms Workspace.Deference.Contrib.ConductWindow.WinWit.h₀
#print axioms Workspace.Deference.Contrib.ConductWindow.WinWit.holds
#print axioms Workspace.Deference.Contrib.ConductWindow.AgainstWit.holds
#print axioms Workspace.Deference.Contrib.ConductWindow.ActWit.Jm
#print axioms Workspace.Deference.Contrib.ConductWindow.ActWit.Jh
#print axioms Workspace.Deference.Contrib.ConductWindow.ActWit.v
#print axioms Workspace.Deference.Contrib.ConductWindow.ActWit.stake_one
#print axioms Workspace.Deference.Contrib.ConductWindow.ActWit.holds
