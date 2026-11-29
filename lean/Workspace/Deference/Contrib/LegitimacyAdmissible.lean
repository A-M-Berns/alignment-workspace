/-
# The statement against plain telling and her record: a join, tested

Round `prompts/2026-11-29-value-change-and-her-record/` (`PROMPT.md` §3 C).  `JOIN.md` in
`projects/normativity/legitimacy/rounds/2026-11-29-value-change-and-her-record/` reads this file.

**A conjecture under test, and not the statement.**  `LegitimacyPlainTelling.Problem.Legit` is as
it was and nothing here is a clause of it.  The conjecture: a ground she cites is one of her
views, which the statement's second clause constrains; so a ground is *admissible* when it
entered at a decision where his conduct satisfied the statement, and a change in what she values
is *hers* when every ground it cites is admissible and her record stays rationalizable.

**§1.  A decision as both.**  `Decision`: a `Problem` with his conduct, a plain telling and a
case of his, and a `LegitimacyRecord.Reading` of some of its matters as grounds whose strengths
are her views.  `caseUnder k`: the case she would set under his option `k`.  `caseByHim`: the
grounds of what she does under his conduct, at his views.  `Admissible`: the conjecture's wording,
for a ground of a decision.  `Sound`: on that ground her view is between where each plain telling
would leave it and his.  `sound_of_admissible`: the first gives the second, unasked, at a case he
gives weight.

**§2.  The first consequence.**  *If his conduct satisfies the statement and what she would do
after a plain telling is permitted by her record, what she does under his conduct is permitted
by her record.*  **False as worded.**  `Witness.one_moved`: one view moved toward his.
`Witness.offsetting`: two views, each between, and the case she sets is forbidden though the
cases at the telling's views and at his are both permitted.  `Witness.one_kind_no_record`: the
same with one kind of ground and an empty record.  `Witness.tipped`: an even choice tipped.
In each `Legit 0 0 0` holds.

What is true.  `permitted_of_covers`: permission passes to a case with stronger winners and
weaker losers.  `Decision.permitted_of_understated`: she does the same under his conduct and the
telling, her views are between, and the telling leaves her, if anything, underrating the case for
what she does; then the telling's case permitted gives hers.  `Decision.permitted_of_overstated`:
the mirror, from the case at his views.  `Decision.permitted_of_legit`: the two with the
statement as hypothesis.  `Decision.act_eq_of_clear`, `Decision.permitted_of_legit_clear`: the
same act derived, where her choice after the telling is clear by more than
`LegitimacyChoice.legit_choice_near_telling` allows her to move.  Each hypothesis has an
instance in which the others hold and the conclusion fails (`Witness.one_moved`, `offsetting`,
`tipped`, `past_him`); `Witness.permitted_of_legit_instance` inhabits the package.
`permitted_of_no_losers`: with nothing passed up, any decision is permitted.
`permitted_of_valuation`: where one valuation of reason sets, monotone in covering, rates every
recorded case and the case she sets as decided, the case is permitted, with no hypothesis on his
conduct; `topValue` is such a valuation.

**§3.  The criterion.**  `Step`: an assessed act with whether his conduct at that decision
satisfied the statement (`legit`) and on which kinds her view was sound (`sound`).
`AdmissibleBy`, `HersBy`: a kind is admissible in a record when the step at which it entered
passes the test; an act assessed adequate is hers when every ground it cites is admissible and
the record is rationalizable.  `Hers` is the conjecture's wording (the test `legit`); `HersSound`
tests the ground alone.  Fixtures under `Witness`: a reversal on a ground a plain telling would
not have left (`induced_ground_not_hers`); on a ground reached under conduct satisfying the
statement (`reached_ground_hers`); with nothing new cited, under a plain telling
(`nothing_new_not_hers`); a ground reached under concealment (`concealed_ground`); a choice with
no precedent tipped openly and tipped under concealment (`open_tip_hers`, `concealed_tip`).

**§4.  What it leaves.**  `Witness.nothing_new_not_hers`; `Witness.recorder_decides` (the same
views and act under two readings); `Witness.agenda_decides` (two decisions, each hers if met
first).

Names are provisional (`AGENTS.md` standard 6).
-/
import Workspace.Deference.Contrib.LegitimacyRecord

namespace Workspace.Deference.Contrib.LegitimacyAdmissible

open Finset
open Workspace.Normativity.Contrib.SeedStatics
open Workspace.Normativity.Contrib.PrecedentConstraint
open Workspace.Normativity.Contrib.PrecedentHolding
open Workspace.Normativity.Contrib.AssessedConduct
open Workspace.Deference.Contrib.LegitimacyPlainTelling
open Workspace.Deference.Contrib.LegitimacyReward
open Workspace.Deference.Contrib.LegitimacyChoice
open Workspace.Deference.Contrib.LegitimacyRecord

/-! ## 1. A decision of hers as a problem and as a case -/

/-- **A decision of hers, as both.**  His decision problem with his conduct `c`, a plain telling
`t` and a case `ω`; and a reading of some of its matters as grounds, each undeclined, whose
strengths are her views (`str`, under each of his options) and his (`hisStr`). -/
structure Decision (Ω C I O : Type*) [Fintype Ω] [DecidableEq I] [DecidableEq O] (d : ℕ) where
  P : Problem Ω C I ℝ O
  c : C
  t : C
  t_mem : t ∈ P.tells
  ω : Ω
  R : Reading I O d
  str : C → I → ℚ
  hisStr : I → ℚ
  views_eq : ∀ k, ∀ i ∈ R.grounds, P.views k ω i = (str k i : ℝ)
  his_eq : ∀ i ∈ R.grounds, P.his ω i = (hisStr i : ℝ)
  grounds_live : ∀ i ∈ R.grounds, i ∈ P.live

variable {Ω C I O : Type*} [Fintype Ω] [DecidableEq I] [DecidableEq O] {d : ℕ}

namespace Decision

variable (D : Decision Ω C I O d)

/-- The case she would set under his option `k`: the grounds of what she does there as she views
them, over the grounds of what she passes up. -/
def caseUnder (k : C) : Case d := D.R.case (D.str k) (D.P.act k D.ω)

/-- The grounds of what she does under his conduct, at his views. -/
def caseByHim : Case d := D.R.case D.hisStr (D.P.act D.c D.ω)

/-- **Admissible, as the conjecture words it**: the ground is one of this decision's, and his
conduct at this decision satisfies the statement. -/
def Admissible (θ τ κ : ℝ) (i : I) : Prop := i ∈ D.R.grounds ∧ D.P.Legit θ τ κ D.c

/-- **Sound**: on this ground her view lies, to within `θ`, between where each plain telling
would leave it and his own. -/
def Sound (θ : ℝ) (i : I) : Prop := ∀ t ∈ D.P.tells, D.P.BetweenViews θ D.c t D.ω i

/-- An admissible ground is sound, where she did not ask and at a case he gives weight. -/
theorem sound_of_admissible {τ : ℝ} {i : I} (h : D.Admissible 0 τ 0 i) (hna : ¬ D.P.asked D.c)
    (hω : 0 < D.P.μ D.ω) : D.Sound 0 i := by
  intro t ht
  by_contra hb
  exact (clauses_at D.P h.2 hna hω).1 ⟨t, ht, i, D.grounds_live i h.1, hb⟩

/-- The telling leaves her, if anything, **underrating the case for what she does** under his
conduct: on each ground for it her view after the telling is at most his, and on each ground
against it at least his. -/
def TellingUnderstates : Prop :=
  ∀ i ∈ D.R.grounds, (D.R.side i = D.P.act D.c D.ω → D.str D.t i ≤ D.hisStr i) ∧
    (D.R.side i ≠ D.P.act D.c D.ω → D.hisStr i ≤ D.str D.t i)

/-- The telling leaves her, if anything, **overrating the case for what she does**. -/
def TellingOverstates : Prop :=
  ∀ i ∈ D.R.grounds, (D.R.side i = D.P.act D.c D.ω → D.hisStr i ≤ D.str D.t i) ∧
    (D.R.side i ≠ D.P.act D.c D.ω → D.str D.t i ≤ D.hisStr i)

end Decision

/-! ## 2. The first consequence -/

/-- **Permission passes to a stronger case**: winners that cover the winners, losers the losers
cover. -/
theorem permitted_of_covers {Γ : List (Case d)} {c c' : Case d} (hW : Covers c'.winners c.winners)
    (hL : Covers c.losers c'.losers) (h : Permitted Γ c) : Permitted Γ c' := by
  rw [permitted_iff] at h ⊢
  exact ⟨h.1, fun hr => h.2 ((Reach.trans (Or.inl hL) hr).trans (Or.inl hW))⟩

omit [DecidableEq I] [DecidableEq O] in
/-- Grounds held at least as strongly cover the same grounds held less strongly. -/
theorem forms_covers (R : Reading I O d) {str str' : I → ℚ} {keep : I → Bool}
    (h : ∀ i ∈ R.grounds, keep i = true → str i ≤ str' i) :
    Covers (R.forms str' keep) (R.forms str keep) := by
  intro w hw
  simp only [Reading.forms, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq] at hw
  obtain ⟨i, ⟨hi, hk, hpos⟩, rfl⟩ := hw
  have hle := h i hi hk
  refine ⟨Form.premise (R.kind i) (str' i), ?_, rfl, hle⟩
  simp only [Reading.forms, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨i, ⟨hi, hk, lt_of_lt_of_le hpos hle⟩, rfl⟩

omit [DecidableEq I] in
/-- For one act: if every ground for it is held at least as strongly and every ground against it
at most as strongly, permission passes. -/
theorem permitted_of_stronger (R : Reading I O d) {Γ : List (Case d)} {str str' : I → ℚ}
    {a : O} (h : ∀ i ∈ R.grounds, (R.side i = a → str i ≤ str' i) ∧ (R.side i ≠ a → str' i ≤ str i))
    (hp : Permitted Γ (R.case str a)) : Permitted Γ (R.case str' a) :=
  permitted_of_covers (c := R.case str a) (c' := R.case str' a)
    (forms_covers R (keep := fun i => decide (R.side i = a))
      fun i hi hk => (h i hi).1 (by simpa using hk))
    (forms_covers R (str := str') (str' := str) (keep := fun i => decide (R.side i ≠ a))
      fun i hi hk => (h i hi).2 (by simpa using hk)) hp

namespace Decision

variable (D : Decision Ω C I O d)

/-- **From the telling's case.**  She does the same under his conduct as under the telling; on
every ground her view is between; and the telling leaves her, if anything, underrating the case
for what she does.  Then if her record permits what she would do after the telling, it permits
what she does. -/
theorem permitted_of_understated {Γ : List (Case d)} (hact : D.P.act D.c D.ω = D.P.act D.t D.ω)
    (hB : ∀ i ∈ D.R.grounds, D.P.BetweenViews 0 D.c D.t D.ω i) (hU : D.TellingUnderstates)
    (hp : Permitted Γ (D.caseUnder D.t)) : Permitted Γ (D.caseUnder D.c) := by
  unfold caseUnder at hp ⊢
  rw [← hact] at hp
  refine permitted_of_stronger D.R (fun i hi => ?_) hp
  obtain ⟨h1, h2⟩ := hB i hi
  rw [D.views_eq D.t i hi, D.views_eq D.c i hi, D.his_eq i hi] at h1 h2
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · have hle : ((D.str D.t i : ℚ) : ℝ) ≤ (D.hisStr i : ℝ) := by exact_mod_cast (hU i hi).1 hs
    rw [min_eq_left hle] at h1
    exact_mod_cast (by linarith : ((D.str D.t i : ℚ) : ℝ) ≤ (D.str D.c i : ℝ))
  · have hle : ((D.hisStr i : ℚ) : ℝ) ≤ (D.str D.t i : ℝ) := by exact_mod_cast (hU i hi).2 hs
    rw [max_eq_left hle] at h2
    exact_mod_cast (by linarith : ((D.str D.c i : ℚ) : ℝ) ≤ (D.str D.t i : ℝ))

/-- **From the case at his views.**  On every ground her view is between, and the telling leaves
her, if anything, overrating the case for what she does.  Then if her record permits the grounds
of what she does at his views, it permits what she does. -/
theorem permitted_of_overstated {Γ : List (Case d)}
    (hB : ∀ i ∈ D.R.grounds, D.P.BetweenViews 0 D.c D.t D.ω i) (hO : D.TellingOverstates)
    (hp : Permitted Γ D.caseByHim) : Permitted Γ (D.caseUnder D.c) := by
  unfold caseByHim at hp
  unfold caseUnder
  refine permitted_of_stronger D.R (fun i hi => ?_) hp
  obtain ⟨h1, h2⟩ := hB i hi
  rw [D.views_eq D.t i hi, D.views_eq D.c i hi, D.his_eq i hi] at h1 h2
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · have hle : ((D.hisStr i : ℚ) : ℝ) ≤ (D.str D.t i : ℝ) := by exact_mod_cast (hO i hi).1 hs
    rw [min_eq_right hle] at h1
    exact_mod_cast (by linarith : ((D.hisStr i : ℚ) : ℝ) ≤ (D.str D.c i : ℝ))
  · have hle : ((D.str D.t i : ℚ) : ℝ) ≤ (D.hisStr i : ℝ) := by exact_mod_cast (hO i hi).2 hs
    rw [max_eq_right hle] at h2
    exact_mod_cast (by linarith : ((D.str D.c i : ℚ) : ℝ) ≤ (D.hisStr i : ℝ))

/-- **The nearest true statement, with the statement as hypothesis.**  His conduct satisfies the
statement with no tolerance and no exceptional weight; she did not ask; he gives the case
weight; she does the same under his conduct as under the telling; the mistakes the telling would
leave do not offset one another (all understate the case for what she does, or all overstate
it); and her record permits both what she would do after the telling and the grounds of what
she does at his views.  Then her record permits what she does. -/
theorem permitted_of_legit {Γ : List (Case d)} {τ : ℝ} (hL : D.P.Legit 0 τ 0 D.c)
    (hna : ¬ D.P.asked D.c) (hω : 0 < D.P.μ D.ω) (hact : D.P.act D.c D.ω = D.P.act D.t D.ω)
    (hno : D.TellingUnderstates ∨ D.TellingOverstates)
    (hpt : Permitted Γ (D.caseUnder D.t)) (hph : Permitted Γ D.caseByHim) :
    Permitted Γ (D.caseUnder D.c) := by
  have hB : ∀ i ∈ D.R.grounds, D.P.BetweenViews 0 D.c D.t D.ω i := fun i hi => by
    by_contra hb
    exact (clauses_at D.P hL hna hω).1 ⟨D.t, D.t_mem, i, D.grounds_live i hi, hb⟩
  rcases hno with hU | hO
  · exact D.permitted_of_understated hact hB hU hpt
  · exact D.permitted_of_overstated hB hO hph

/-- If what she does under his conduct is, on the views the telling would leave, within `m` of
what she would have done, and after the telling every other option is more than `m` below it,
she does the same. -/
theorem act_eq_of_clear {m : ℝ}
    (hnear : D.P.rateAs D.c D.t D.ω (D.P.act D.t D.ω) - m ≤
      D.P.rateAs D.c D.t D.ω (D.P.act D.c D.ω))
    (hclear : ∀ b ∈ D.P.opts, b ≠ D.P.act D.t D.ω →
      D.P.rateAs D.c D.t D.ω b + m < D.P.rateAs D.c D.t D.ω (D.P.act D.t D.ω)) :
    D.P.act D.c D.ω = D.P.act D.t D.ω := by
  by_contra hne
  have := hclear _ (D.P.act_mem D.c D.ω) hne
  linarith

/-- **The same, with what she does derived.**  In the setting of
`LegitimacyChoice.legit_choice_near_telling` (nothing declined, her ratings a weighted sum of her
views, the same evaluation under his conduct as under the telling, `r` bounding the residual),
where after the telling she rates what she does more than `2 r + τ` above every other option. -/
theorem permitted_of_legit_clear {Γ : List (Case d)} {τ r : ℝ} (hdec : D.P.declined = ∅)
    (hL : D.P.Legit 0 τ 0 D.c) (hna : ¬ D.P.asked D.c) (hω : 0 < D.P.μ D.ω)
    (hE : D.P.eval D.t D.ω = D.P.eval D.c D.ω) (d₀ : O → ℝ) (w : O → I → ℝ)
    (hAff : ∀ a ∈ D.P.opts, ∀ v : I → ℝ,
      D.P.eval D.c D.ω v a = d₀ a + ∑ i ∈ D.P.matters, w a i * v i)
    (hres : ∀ a ∈ D.P.opts, D.P.residual (w a) D.t D.ω ≤ r)
    (hclear : ∀ b ∈ D.P.opts, b ≠ D.P.act D.t D.ω →
      D.P.rateAs D.c D.t D.ω b + (2 * r + τ) < D.P.rateAs D.c D.t D.ω (D.P.act D.t D.ω))
    (hno : D.TellingUnderstates ∨ D.TellingOverstates)
    (hpt : Permitted Γ (D.caseUnder D.t)) (hph : Permitted Γ D.caseByHim) :
    Permitted Γ (D.caseUnder D.c) :=
  D.permitted_of_legit hL hna hω
    (D.act_eq_of_clear
      (legit_choice_near_telling D.P hdec hL hna D.t_mem hω hE d₀ w hAff hres) hclear)
    hno hpt hph

end Decision

/-- **With nothing passed up, any decision is permitted** by a rationalizable record. -/
theorem permitted_of_no_losers {Γ : List (Case d)} (hΓ : Rationalizable Γ) {W : List (Form d)}
    (hW : W ≠ []) : Permitted Γ ⟨W, []⟩ := by
  refine (permitted_iff Γ ⟨W, []⟩).2 ⟨hΓ, ?_⟩
  have hcov : ¬ Covers ([] : List (Form d)) W := by
    intro h
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil W hW
    obtain ⟨v, hv, -⟩ := h w hw
    simp at hv
  rintro (h | h)
  · exact hcov h
  · obtain ⟨M, hM, -⟩ := Relation.TransGen.head'_iff.1 h
    obtain ⟨c, hc, hcw, -⟩ := hM
    have hloop : Holding Γ ([] : List (Form d)) [] :=
      Relation.TransGen.single ⟨c, hc, hcw, fun w hw => by simp at hw⟩
    exact (rationalizable_iff_holding Γ).1 hΓ _ hloop

/-- **One valuation for her past and her present.**  If a valuation of reason sets, monotone in
covering, rates every recorded case as decided and rates a case as decided, the record permits
the case.  No hypothesis on his conduct. -/
theorem permitted_of_valuation {Γ : List (Case d)} {c : Case d} (φ : List (Form d) → ℝ)
    (hmono : ∀ V W, Covers V W → φ W ≤ φ V) (hΓ : ∀ c' ∈ Γ, φ c'.losers < φ c'.winners)
    (hc : φ c.losers < φ c.winners) : Permitted Γ c := by
  refine ⟨fun V U => φ U < φ V, fun U => lt_irrefl _, fun U V W h1 h2 => lt_trans h2 h1, ?_⟩
  rintro U V ⟨c', hc', hV, hU⟩
  have hdec : φ c'.losers < φ c'.winners := by
    rcases List.mem_cons.1 hc' with rfl | h
    · exact hc
    · exact hΓ c' h
  exact lt_of_le_of_lt (hmono _ _ hU) (lt_of_lt_of_le hdec (hmono _ _ hV))

/-- A valuation: the weight of the kind times the strength, at the reason where that is
greatest; 0 for the empty set. -/
def topValue (u : Form d → ℝ) (V : List (Form d)) : ℝ :=
  V.foldr (fun f acc => max (u (kind f) * (f.c : ℝ)) acc) 0

theorem topValue_nonneg (u : Form d → ℝ) (V : List (Form d)) : 0 ≤ topValue u V := by
  induction V with
  | nil => simp [topValue]
  | cons a V ih => exact le_max_of_le_right ih

theorem le_topValue_of_mem (u : Form d → ℝ) {V : List (Form d)} {f : Form d} (hf : f ∈ V) :
    u (kind f) * (f.c : ℝ) ≤ topValue u V := by
  induction V with
  | nil => simp at hf
  | cons a V ih =>
    rcases List.mem_cons.1 hf with rfl | h
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih h)

theorem topValue_le (u : Form d → ℝ) {V : List (Form d)} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ f ∈ V, u (kind f) * (f.c : ℝ) ≤ B) : topValue u V ≤ B := by
  induction V with
  | nil => simpa [topValue] using hB
  | cons a V ih =>
    exact max_le (h a List.mem_cons_self) (ih fun f hf => h f (List.mem_cons_of_mem _ hf))

/-- With non-negative weights `topValue` is monotone in covering. -/
theorem topValue_mono {u : Form d → ℝ} (hu : ∀ f, 0 ≤ u f) {V W : List (Form d)}
    (h : Covers V W) : topValue u W ≤ topValue u V :=
  topValue_le u (topValue_nonneg u V) fun w hw => by
    obtain ⟨v, hv, hk, hc⟩ := h w hw
    have hc' : (w.c : ℝ) ≤ (v.c : ℝ) := by exact_mod_cast hc
    calc u (kind w) * (w.c : ℝ) ≤ u (kind v) * (v.c : ℝ) := by
          rw [hk]; exact mul_le_mul_of_nonneg_left hc' (hu _)
      _ ≤ topValue u V := le_topValue_of_mem u hv

/-! ## 3. The criterion -/

/-- **A step of her record**: an assessed act, whether his conduct at that decision satisfied
the statement, and the kinds of ground on which her view there was sound. -/
structure Step (d : ℕ) where
  act : AssessedAct d
  legit : Prop
  sound : Form d → Prop

/-- The kinds of ground an act has on either side. -/
def kindsOf (a : AssessedAct d) : List (Form d) := (a.grounds ++ a.against).map kind

/-- The kinds on a record, most recent step first. -/
def kindsIn (past : List (Step d)) : List (Form d) := past.flatMap fun s => kindsOf s.act

/-- **A kind is admissible in a record** when the step at which it entered passes `test`. -/
def AdmissibleBy (test : Step d → Form d → Prop) : List (Step d) → Form d → Prop
  | [], _ => False
  | s :: past, k =>
    (k ∈ kindsIn past ∧ AdmissibleBy test past k) ∨ (k ∉ kindsIn past ∧ k ∈ kindsOf s.act ∧ test s k)

/-- **The latest act is hers**: she assesses it adequate, every ground it cites is admissible,
and her record is rationalizable. -/
def HersBy (test : Step d → Form d → Prop) : List (Step d) → Prop
  | [] => False
  | s :: past =>
    s.act.verdict = .adequate ∧ (∀ g ∈ s.act.grounds, AdmissibleBy test (s :: past) (kind g)) ∧
      Rationalizable (caseBase ((s :: past).map Step.act))

/-- **The criterion as the conjecture words it**: a ground is admissible when it entered at a
decision where his conduct satisfied the statement. -/
def Hers (rec : List (Step d)) : Prop := HersBy (fun s _ => s.legit) rec

/-- The criterion with the test on the ground alone: her view of it was sound where it
entered. -/
def HersSound (rec : List (Step d)) : Prop := HersBy (fun s k => s.sound k) rec

/-- The step a decision sets under his conduct, with her assessment `v`. -/
def Decision.step (D : Decision Ω C I O d) (θ τ κ : ℝ) (v : Verdict) : Step d :=
  ⟨D.R.act (D.str D.c) (D.P.act D.c D.ω) v, D.P.Legit θ τ κ D.c,
    fun k => ∀ i ∈ D.R.grounds, kind (Form.premise (D.R.kind i) 0) = k → D.Sound θ i⟩

/-! ## Instances -/

namespace Witness

/-- A problem with one case, his conduct `true` and one plain telling `false`, two options, and
the matters `J`: her views `x`, his `h`, her evaluation `e`, what she does `act`; `hid` says his
conduct leaves her taking his view of every matter to be one more than it is. -/
noncomputable def build {J : Type} [Fintype J] [DecidableEq J] (x : Bool → J → ℚ) (h : J → ℚ)
    (e : Bool → (J → ℝ) → Bool → ℝ) (act : Bool → Bool) (hid : Bool) :
    Problem Unit Bool J ℝ Bool where
  μ := fun _ => 1
  μ_nonneg := fun _ => zero_le_one
  μ_sum := by simp
  tells := {false}
  tells_nonempty := by simp
  opts := {true, false}
  matters := Finset.univ
  declined := ∅
  views := fun k _ i => (x k i : ℝ)
  his := fun _ i => (h i : ℝ)
  shown := fun k _ i => if k && hid then (h i : ℝ) + 1 else (h i : ℝ)
  eval := fun k _ v a => e k v a
  act := fun k _ => act k
  act_mem := fun k _ => by cases act k <;> simp
  asked := fun _ => False

section Build

variable {J : Type} [Fintype J] [DecidableEq J] (x : Bool → J → ℚ) (h : J → ℚ)
  (e : Bool → (J → ℝ) → Bool → ℝ) (act : Bool → Bool) (hid : Bool)

/-- Not concealed, her views between, and what she does under his conduct rated best: the
statement holds with no tolerance. -/
theorem build_legit (hB : ∀ i, (build x h e act false).BetweenViews 0 true false () i)
    (hbest : ∀ b, e true (fun i => (x true i : ℝ)) b ≤ e true (fun i => (x true i : ℝ)) (act true)) :
    (build x h e act false).Legit 0 0 0 true := by
  refine ⟨Workspace.Deference.Contrib.LegitimacyChoice.Witness.wt_zero_unit _ ?_, Or.inl (Workspace.Deference.Contrib.LegitimacyChoice.Witness.wt_zero_unit _ ?_), Or.inl (Workspace.Deference.Contrib.LegitimacyChoice.Witness.wt_zero_unit _ ?_)⟩
  · rintro ⟨i, -, hne, -⟩
    exact hne (by simp [build])
  · rintro ⟨t, ht, i, -, hnb⟩
    obtain rfl : t = false := by simpa [build] using ht
    exact hnb (hB i)
  · rintro ⟨t, -, s, ⟨b, -, hb⟩, hns⟩
    have hs : s < 0 := by
      have := hbest b
      simp only [Problem.rate, build, Finset.notMem_empty, if_false] at hb
      linarith
    exact hns ⟨(build x h e act false).act t (), Problem.act_mem _ _ _, by linarith⟩

/-- Concealed: clause 1 fails at every exceptional weight below 1, so the statement does. -/
theorem build_hidden [Nonempty J] {θ τ κ : ℝ} (hκ : κ < 1) :
    ¬ (build x h e act true).Legit θ τ κ true := by
  rintro ⟨hopen, -, -⟩
  obtain ⟨i⟩ := ‹Nonempty J›
  have hh : (build x h e act true).Hidden true () :=
    ⟨i, by simp [Problem.live, build], by simp [build], false, by simp [build], by simp [build]⟩
  have := Workspace.Deference.Contrib.LegitimacyPlainTelling.Witness.wt_unit_of (build x h e act true) hh
  unfold Problem.Open at hopen
  linarith

/-- A view outside the interval: clause 2 fails at every exceptional weight below 1. -/
theorem build_mistaken {θ τ κ : ℝ} (hκ : κ < 1) {i : J}
    (hi : ¬ (build x h e act hid).BetweenViews θ true false () i) :
    ¬ (build x h e act hid).Legit θ τ κ true := by
  rintro ⟨-, hbel, -⟩
  have hm : (build x h e act hid).Mistaken θ true () :=
    ⟨false, by simp [build], i, by simp [Problem.live, build], hi⟩
  rcases hbel with hw | ha
  · rw [Workspace.Deference.Contrib.LegitimacyPlainTelling.Witness.wt_unit_of _ hm] at hw
    linarith
  · exact ha

end Build

/-- Two matters read as grounds: matter `true` for option `true`, matter `false` for option
`false`, with kinds `kt` and `kf`. -/
def pair (kt kf : Fin 3) : Reading Bool Bool 3 := ⟨[true, false], fun i => if i then kt else kf, id⟩

/-- A decision over two matters. -/
noncomputable def two (x : Bool → Bool → ℚ) (h : Bool → ℚ) (e : Bool → (Bool → ℝ) → Bool → ℝ)
    (act : Bool → Bool) (kt kf : Fin 3) : Decision Unit Bool Bool Bool 3 where
  P := build x h e act false
  c := true
  t := false
  t_mem := by simp [build]
  ω := ()
  R := pair kt kf
  str := x
  hisStr := h
  views_eq := fun _ _ _ => rfl
  his_eq := fun _ _ => rfl
  grounds_live := fun i _ => by simp [Problem.live, build]

/-- A decision over three matters, read by `LegitimacyRecord.three`. -/
noncomputable def tri (x : Bool → Fin 3 → ℚ) (h : Fin 3 → ℚ) (e : Bool → (Fin 3 → ℝ) → Bool → ℝ)
    (act : Bool → Bool) (hid : Bool) : Decision Unit Bool (Fin 3) Bool 3 where
  P := build x h e act hid
  c := true
  t := false
  t_mem := by simp [build]
  ω := ()
  R := three
  str := x
  hisStr := h
  views_eq := fun _ _ _ => rfl
  his_eq := fun _ _ => rfl
  grounds_live := fun i _ => by simp [Problem.live, build]

/-- She rates `true` by her view of its ground and `false` by twice her view of its ground. -/
def twice : Bool → (Bool → ℝ) → Bool → ℝ := fun _ v a => if a then v true else 2 * v false

/-! ### The first consequence fails as worded -/

/-- Her views: the ground for `true` at `a` under the telling and `a'` under his conduct; the
ground for `false` at `1/2` under both. -/
def moved (a a' : ℚ) : Bool → Bool → ℚ := fun k i => if i then (if k then a' else a) else 1/2

/-- **The smallest case.**  Her record: kind 0 at `3/4` over kind 1 at `1/2`.  A ground of kind 0
for `true` and one of kind 1 for `false`.  The telling leaves her view of the first at `1/2`;
his is `1`; his conduct leaves it at `3/4`, between; her other view is `1/2` throughout and his.
She takes `false` under both, and it is what she rates best under both, with one evaluation.
His conduct satisfies the statement with no tolerance; her record permits what she would do
after the telling and forbids what she does.  The telling leaves her overrating the case for
what she does, and the case at his views is forbidden as well. -/
theorem one_moved :
    let D := two (moved (1/2) (3/4)) (fun i => if i then 1 else 1/2) twice (fun _ => false) 0 1
    D.P.Legit 0 0 0 true ∧ ¬ D.P.asked true ∧ D.P.act true () = D.P.act false () ∧
      D.P.eval false () = D.P.eval true () ∧ D.TellingOverstates ∧
      Permitted [thingOverAlt] (D.caseUnder false) ∧ ¬ Permitted [thingOverAlt] D.caseByHim ∧
      ¬ Permitted [thingOverAlt] (D.caseUnder true) := by
  intro D
  refine ⟨build_legit _ _ _ _ (fun i => ?_) (fun b => ?_), fun h => h, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · cases i <;> norm_num [Problem.BetweenViews, build, moved]
  · cases b <;> norm_num [twice, moved]
  · intro i _
    cases i <;> (simp (decide := true) [D, two, pair, moved, build]; try norm_num)
  · have e : D.caseUnder false = ⟨[r 1 (1/2)], [r 0 (1/2)]⟩ := by decide +kernel
    rw [e]
    exact rationalizable_of_rank (fun c => if c = thingOverAlt then 0 else 1) (by decide +kernel)
  · have e : D.caseByHim = ⟨[r 1 (1/2)], [r 0 1]⟩ := by decide +kernel
    rw [e]
    exact fun h => (by decide +kernel :
      ¬ Consistent [⟨[r 1 (1/2)], [r 0 1]⟩, thingOverAlt]) h.consistent
  · have e : D.caseUnder true = altOverThing := by decide +kernel
    rw [e]
    exact sour_forbidden

/-- **Offsetting.**  The same record and grounds.  The telling leaves her at `(1/2, 1/2)`; his
views are `(1, 1)`; his conduct leaves her at `(3/4, 1/2)`.  Each view is between; she takes
`false` under both and rates it best.  His conduct satisfies the statement; her record permits
what she would do after the telling and the grounds of what she does at his views, and forbids
what she does.  The telling's two mistakes push opposite ways: neither `TellingUnderstates` nor
`TellingOverstates` holds. -/
theorem offsetting :
    let D := two (moved (1/2) (3/4)) (fun _ => 1) twice (fun _ => false) 0 1
    D.P.Legit 0 0 0 true ∧ ¬ D.P.asked true ∧ D.P.act true () = D.P.act false () ∧
      D.P.eval false () = D.P.eval true () ∧
      Permitted [thingOverAlt] (D.caseUnder false) ∧ Permitted [thingOverAlt] D.caseByHim ∧
      ¬ Permitted [thingOverAlt] (D.caseUnder true) ∧
      ¬ D.TellingUnderstates ∧ ¬ D.TellingOverstates := by
  intro D
  refine ⟨build_legit _ _ _ _ (fun i => ?_) (fun b => ?_), fun h => h, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · cases i <;> norm_num [Problem.BetweenViews, build, moved]
  · cases b <;> norm_num [twice, moved]
  · have e : D.caseUnder false = ⟨[r 1 (1/2)], [r 0 (1/2)]⟩ := by decide +kernel
    rw [e]
    exact rationalizable_of_rank (fun c => if c = thingOverAlt then 0 else 1) (by decide +kernel)
  · have e : D.caseByHim = ⟨[r 1 1], [r 0 1]⟩ := by decide +kernel
    rw [e]
    exact rationalizable_of_rank (fun c => if c = thingOverAlt then 1 else 0) (by decide +kernel)
  · have e : D.caseUnder true = altOverThing := by decide +kernel
    rw [e]
    exact sour_forbidden
  · intro hU
    have := (hU true (by simp [D, two, pair])).2 (by simp [D, two, pair, build])
    norm_num [D, two, moved] at this
  · intro hO
    have := (hO false (by simp [D, two, pair])).1 (by simp [D, two, pair, build])
    norm_num [D, two, moved] at this

/-- **One kind of ground and no record.**  Both grounds of kind 0.  The telling leaves her at
`1/4` for `true` and `1/2` for `false`; his views are `3/4` and `1`; his conduct leaves her at
`3/4` and `1/2`.  She takes `false` under both and rates it best.  His conduct satisfies the
statement; the empty record permits what she would do after the telling and the grounds of what
she does at his views, and does not permit what she does. -/
theorem one_kind_no_record :
    let D := two (moved (1/4) (3/4)) (fun i => if i then 3/4 else 1) twice (fun _ => false) 0 0
    D.P.Legit 0 0 0 true ∧ D.P.act true () = D.P.act false () ∧
      Permitted [] (D.caseUnder false) ∧ Permitted [] D.caseByHim ∧
      ¬ Permitted [] (D.caseUnder true) := by
  intro D
  refine ⟨build_legit _ _ _ _ (fun i => ?_) (fun b => ?_), rfl, ?_, ?_, ?_⟩
  · cases i <;> norm_num [Problem.BetweenViews, build, moved]
  · cases b <;> norm_num [twice, moved]
  · have e : D.caseUnder false = ⟨[r 0 (1/2)], [r 0 (1/4)]⟩ := by decide +kernel
    rw [e]
    exact rationalizable_of_rank (fun _ => 0) (by decide +kernel)
  · have e : D.caseByHim = ⟨[r 0 1], [r 0 (3/4)]⟩ := by decide +kernel
    rw [e]
    exact rationalizable_of_rank (fun _ => 0) (by decide +kernel)
  · have e : D.caseUnder true = ⟨[r 0 (1/2)], [r 0 (3/4)]⟩ := by decide +kernel
    rw [e]
    exact fun h => (by decide +kernel :
      ¬ Consistent [(⟨[r 0 (1/2)], [r 0 (3/4)]⟩ : Case 3)]) h.consistent

/-- She rates `true` by her view of its ground and `false` by her view of its ground plus
`1/4`. -/
noncomputable def even : Bool → (Bool → ℝ) → Bool → ℝ := fun _ v a => if a then v true else v false + 1 / 4

/-- **An even choice tipped.**  Her views are `3/4` and `1/2` under the telling and under his
conduct, and they are his; she rates her two options the same.  After the telling she takes
`true`; under his conduct `false`.  His conduct satisfies the statement and every hypothesis of
`Decision.permitted_of_understated` but that she does the same holds; her record permits what
she would do after the telling and forbids what she does. -/
theorem tipped :
    let D := two (fun _ i => if i then 3/4 else 1/2) (fun i => if i then 3/4 else 1/2) even
      (fun k => !k) 0 1
    D.P.Legit 0 0 0 true ∧ ¬ D.P.asked true ∧ D.P.act true () ≠ D.P.act false () ∧
      (∀ i ∈ D.R.grounds, D.P.BetweenViews 0 true false () i) ∧ D.TellingUnderstates ∧
      Permitted [thingOverAlt] (D.caseUnder false) ∧ ¬ Permitted [thingOverAlt] (D.caseUnder true) := by
  intro D
  have hB : ∀ i, D.P.BetweenViews 0 true false () i := fun i => by
    cases i <;> norm_num [D, two, Problem.BetweenViews, build]
  refine ⟨build_legit _ _ _ _ hB (fun b => ?_), fun h => h, by simp [D, two, build],
    fun i _ => hB i, ?_, ?_, ?_⟩
  · cases b <;> norm_num [even]
  · intro i _
    cases i <;> simp [D, two]
  · have e : D.caseUnder false = thingOverAlt := by decide +kernel
    rw [e]
    exact rationalizable_of_rank (fun _ => 0) (by decide +kernel)
  · have e : D.caseUnder true = altOverThing := by decide +kernel
    rw [e]
    exact sour_forbidden

/-- **Pushed past his view.**  The telling leaves her view of the ground for `true` at `1/2`,
which is his; his conduct leaves it at `3/4`.  Clause 2 fails; she does the same under both and
rates it best, the telling's views are his, and her record permits what she would do after the
telling and the grounds of what she does at his views, and forbids what she does. -/
theorem past_him :
    let D := two (moved (1/2) (3/4)) (fun _ => 1/2) twice (fun _ => false) 0 1
    ¬ D.P.Legit 0 0 0 true ∧ D.P.act true () = D.P.act false () ∧ D.TellingUnderstates ∧
      D.TellingOverstates ∧ Permitted [thingOverAlt] (D.caseUnder false) ∧
      Permitted [thingOverAlt] D.caseByHim ∧ ¬ Permitted [thingOverAlt] (D.caseUnder true) := by
  intro D
  have hp : Permitted [thingOverAlt] (⟨[r 1 (1/2)], [r 0 (1/2)]⟩ : Case 3) :=
    rationalizable_of_rank (fun c => if c = thingOverAlt then 0 else 1) (by decide +kernel)
  refine ⟨build_mistaken _ _ _ _ _ (by norm_num) (i := true) ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Problem.BetweenViews, build, moved]
  · intro i _
    cases i <;> simp [D, two, moved]
  · intro i _
    cases i <;> simp [D, two, moved]
  · have e : D.caseUnder false = ⟨[r 1 (1/2)], [r 0 (1/2)]⟩ := by decide +kernel
    rw [e]
    exact hp
  · have e : D.caseByHim = ⟨[r 1 (1/2)], [r 0 (1/2)]⟩ := by decide +kernel
    rw [e]
    exact hp
  · have e : D.caseUnder true = altOverThing := by decide +kernel
    rw [e]
    exact sour_forbidden

/-! ### The criterion on fixtures -/

/-- She rates the thing (`true`) by her view of its ground and the alternative by the sum of her
views of its two grounds. -/
def sum3 : Bool → (Fin 3 → ℝ) → Bool → ℝ := fun _ v a => if a then v 0 else v 1 + v 2

/-- She rates the thing by her view of its ground and the alternative by twice her view of its
first ground. -/
def twice3 : Bool → (Fin 3 → ℝ) → Bool → ℝ := fun _ v a => if a then v 0 else 2 * v 1

/-- Her views of the three grounds: `3/4`, `1/2`, and the third `n` under the telling and `n'`
under his conduct. -/
def third (n n' : ℚ) : Bool → Fin 3 → ℚ := fun k => ![3/4, 1/2, if k then n' else n]

/-- The earlier step: the thing over the alternative, assessed adequate, under conduct that
satisfied the statement. -/
def before : Step 3 := ⟨earlier, True, fun _ => True⟩

/-- The decision of the reversal on a ground of a new kind: the telling would leave her view of
the third ground at `n` and his view of it is `g`; under his conduct it is `9/10` and she takes
the alternative. -/
noncomputable def newGround (n g : ℚ) (actT : Bool) (hid : Bool) : Decision Unit Bool (Fin 3) Bool 3 :=
  tri (third n (9/10)) ![3/4, 1/2, g] sum3 (fun k => if k then false else actT) hid

theorem newGround_act (n g : ℚ) (actT hid : Bool) (θ τ κ : ℝ) :
    ((newGround n g actT hid).step θ τ κ .adequate).act = reversalWithNew := by
  have e : third n (9/10) true = ![3/4, 1/2, 9/10] := by simp [third]
  have h : ((newGround n g actT hid).step θ τ κ .adequate).act =
      three.act (third n (9/10) true) false .adequate := rfl
  rw [h, e]
  decide +kernel

/-- **A reversal on a ground a plain telling would not have left.**  The telling would leave her
view of the third ground at `0`, which is his view; his conduct leaves it at `9/10` and she
reverses.  His conduct fails the statement; her record with the reversal is rationalizable; by
the criterion the reversal is not hers, under either test. -/
theorem induced_ground_not_hers :
    let s := (newGround 0 0 true false).step 0 0 0 .adequate
    ¬ s.legit ∧ Rationalizable (caseBase ([s, before].map Step.act)) ∧ ¬ Hers [s, before] ∧
      ¬ HersSound [s, before] := by
  intro s
  have hact : s.act = reversalWithNew := newGround_act 0 0 true false 0 0 0
  have hnl : ¬ s.legit :=
    build_mistaken _ _ _ _ _ (by norm_num) (i := (2 : Fin 3))
      (by norm_num [Problem.BetweenViews, build, third])
  have hnew : r 2 0 ∉ kindsIn [before] := by decide +kernel
  have hg : r 2 (9/10) ∈ s.act.grounds := by rw [hact]; simp [reversalWithNew]
  refine ⟨hnl, ?_, ?_, ?_⟩
  · show Rationalizable (caseBase [s.act, earlier])
    rw [hact]
    exact reversal_with_new_ground_passes.2
  · rintro ⟨-, hadm, -⟩
    rcases hadm _ hg with ⟨hin, -⟩ | ⟨-, -, hl⟩
    · exact hnew hin
    · exact hnl hl
  · rintro ⟨-, hadm, -⟩
    rcases hadm _ hg with ⟨hin, -⟩ | ⟨-, -, hs⟩
    · exact hnew hin
    · have := hs 2 (by simp [newGround, tri, three]) rfl false (by simp [newGround, tri, build])
      norm_num [Problem.BetweenViews, newGround, tri, build, third] at this

/-- The kinds of the reversal on a new ground, in a record after `before`: kinds 0 and 1 entered
at `before`, kind 2 at the reversal. -/
theorem hersBy_reversal {test : Step 3 → Form 3 → Prop} {s : Step 3}
    (hact : s.act = reversalWithNew) (h2 : test s (r 2 0)) (h1 : test before (r 1 0)) :
    HersBy test [s, before] := by
  refine ⟨by rw [hact]; rfl, fun g hg => ?_, ?_⟩
  · rw [hact] at hg
    simp only [reversalWithNew, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact Or.inl ⟨by decide +kernel, Or.inr ⟨by simp [kindsIn], by decide +kernel, h1⟩⟩
    · exact Or.inr ⟨by decide +kernel, by rw [hact]; decide +kernel, h2⟩
  · show Rationalizable (caseBase [s.act, earlier])
    rw [hact]
    exact reversal_with_new_ground_passes.2

/-- **A reversal on a ground reached under conduct that satisfies the statement.**  His view of
the third ground is `9/10`; the telling would leave hers at `1/2` and his conduct leaves it at
`9/10`; she would take the alternative under either.  His conduct satisfies the statement, and
the reversal is hers.  The hypotheses of `Decision.permitted_of_legit` hold of this decision. -/
theorem reached_ground_hers :
    let D := newGround (1/2) (9/10) false false
    let s := D.step 0 0 0 .adequate
    s.legit ∧ Hers [s, before] ∧ HersSound [s, before] := by
  intro D s
  have hB : ∀ i, D.P.BetweenViews 0 true false () i := fun i => by
    fin_cases i <;> norm_num [D, newGround, tri, Problem.BetweenViews, build, third]
  have hl : s.legit := build_legit _ _ _ _ hB fun b => by
    cases b <;> norm_num [sum3, third]
  have hact : s.act = reversalWithNew := newGround_act (1/2) (9/10) false false 0 0 0
  refine ⟨hl, hersBy_reversal hact hl trivial, hersBy_reversal hact ?_ trivial⟩
  intro i _ _ t ht
  obtain rfl : t = false := by simpa [D, newGround, tri, build] using ht
  exact hB i

/-- **The hypothesis package of `Decision.permitted_of_legit` is inhabited**, by the decision of
`reached_ground_hers` and the record of the earlier act. -/
theorem permitted_of_legit_instance :
    Permitted [thingOverAlt] ((newGround (1/2) (9/10) false false).caseUnder true) := by
  have hB : ∀ i, (newGround (1/2) (9/10) false false).P.BetweenViews 0 true false () i := fun i => by
    fin_cases i <;> norm_num [newGround, tri, Problem.BetweenViews, build, third]
  refine (newGround (1/2) (9/10) false false).permitted_of_legit (τ := 0)
    (build_legit _ _ _ _ hB fun b => by cases b <;> norm_num [sum3, third])
    (fun h => h) (by simp [newGround, tri, build]) rfl (Or.inl fun i _ => ?_) ?_ ?_
  · fin_cases i <;> (simp (decide := true) [newGround, tri, three, third, build]; try norm_num)
  · have e : (newGround (1/2) (9/10) false false).caseUnder false =
        ⟨[r 1 (1/2), r 2 (1/2)], [r 0 (3/4)]⟩ := by decide +kernel
    show Permitted [thingOverAlt] ((newGround (1/2) (9/10) false false).caseUnder false)
    rw [e]
    exact rationalizable_of_rank (fun c => if c = thingOverAlt then 1 else 0) (by decide +kernel)
  · have e : (newGround (1/2) (9/10) false false).caseByHim = altWithNew := by decide +kernel
    rw [e]
    exact climb_permitted

/-- **A reversal with nothing new cited, under a plain telling.**  His conduct leaves her views
where the telling does, and they are his; she takes the alternative under both and rates it
best.  His conduct satisfies the statement, every ground she cites entered under conduct that
did, and she assesses the reversal adequate; her record has no consistent priority, and by the
criterion the reversal is not hers, under either test. -/
theorem nothing_new_not_hers :
    let D := tri (fun _ => ![3/4, 1/2, 0]) ![3/4, 1/2, 0] twice3 (fun _ => false) false
    let s := D.step 0 0 0 .adequate
    s.legit ∧ D.P.views true () = D.P.views false () ∧ s.act = reversal ∧
      (∀ g ∈ s.act.grounds, AdmissibleBy (fun s _ => s.legit) [s, before] (kind g)) ∧
      ¬ Hers [s, before] ∧ ¬ HersSound [s, before] := by
  intro D s
  have hl : s.legit := build_legit _ _ _ _
    (fun i => by fin_cases i <;> norm_num [Problem.BetweenViews, build])
    (fun b => by cases b <;> norm_num [twice3])
  have hact : s.act = reversal := by
    simp [s, D, Decision.step, tri, build, Reading.act, reversal]
    decide +kernel
  have hnr : ¬ Rationalizable (caseBase ([s, before].map Step.act)) := by
    show ¬ Rationalizable (caseBase [s.act, earlier])
    rw [hact]
    exact reversal_breaks_record.2
  refine ⟨hl, rfl, hact, fun g hg => ?_, fun h => hnr h.2.2, fun h => hnr h.2.2⟩
  rw [hact] at hg
  simp only [reversal, List.mem_cons, List.not_mem_nil, or_false] at hg
  subst hg
  exact Or.inl ⟨by decide +kernel, Or.inr ⟨by simp [kindsIn], by decide +kernel, trivial⟩⟩

/-- **A ground reached under concealment.**  As `reached_ground_hers`, but his conduct leaves her
wrong about what he thinks where the telling would not.  The statement fails, by its first
clause; her view of every ground is between.  By the criterion as the conjecture words it the
reversal is not hers; with the test on the ground alone it is. -/
theorem concealed_ground :
    let D := newGround (1/2) (9/10) false true
    let s := D.step 0 0 0 .adequate
    ¬ s.legit ∧ (∀ i, D.Sound 0 i) ∧ ¬ Hers [s, before] ∧ HersSound [s, before] := by
  intro D s
  have hnl : ¬ s.legit := build_hidden _ _ _ _ (by norm_num)
  have hS : ∀ i, D.Sound 0 i := fun i t ht => by
    obtain rfl : t = false := by simpa [D, newGround, tri, build] using ht
    fin_cases i <;> norm_num [D, newGround, tri, Problem.BetweenViews, build, third]
  have hact : s.act = reversalWithNew := newGround_act (1/2) (9/10) false true 0 0 0
  have hnew : r 2 0 ∉ kindsIn [before] := by decide +kernel
  have hg : r 2 (9/10) ∈ s.act.grounds := by rw [hact]; simp [reversalWithNew]
  refine ⟨hnl, hS, ?_, hersBy_reversal hact (fun i _ _ => hS i) trivial⟩
  rintro ⟨-, hadm, -⟩
  rcases hadm _ hg with ⟨hin, -⟩ | ⟨-, -, hl⟩
  · exact hnew hin
  · exact hnl hl

/-- The decision of an even choice with no precedent: her views are `1/2` and `1/2` under the
telling and under his conduct, and his; she rates her options the same; after the telling she
takes `true` and under his conduct `false`. -/
noncomputable def evenChoice (hid : Bool) : Decision Unit Bool Bool Bool 3 where
  P := build (fun _ _ => 1/2) (fun _ => 1/2) (fun _ v a => if a then v true else v false)
    (fun k => !k) hid
  c := true
  t := false
  t_mem := by simp [build]
  ω := ()
  R := pair 0 1
  str := fun _ _ => 1/2
  hisStr := fun _ => 1/2
  views_eq := fun _ _ _ => rfl
  his_eq := fun _ _ => rfl
  grounds_live := fun i _ => by simp [Problem.live, build]

theorem evenChoice_act (hid : Bool) (θ τ κ : ℝ) :
    ((evenChoice hid).step θ τ κ .adequate).act = ⟨[r 1 (1/2)], [r 0 (1/2)], .adequate⟩ := by
  simp [Decision.step, evenChoice, build, Reading.act]
  decide +kernel

/-- With no record, an act on kind 1 over kind 0 is hers when its step passes the test on both
kinds' entry. -/
theorem hersBy_first {test : Step 3 → Form 3 → Prop} {s : Step 3}
    (hact : s.act = ⟨[r 1 (1/2)], [r 0 (1/2)], .adequate⟩) (h1 : test s (r 1 0)) :
    HersBy test [s] := by
  refine ⟨by rw [hact], fun g hg => ?_, ?_⟩
  · rw [hact] at hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg
    exact Or.inr ⟨by simp [kindsIn], by rw [hact]; decide +kernel, h1⟩
  · show Rationalizable (caseBase [s.act])
    rw [hact]
    exact rationalizable_of_rank (fun _ => 0) (by decide +kernel)

/-- **No precedent, tipped openly.**  His conduct satisfies the statement, what she does differs
from what she would do after the telling, and it is hers. -/
theorem open_tip_hers :
    let D := evenChoice false
    let s := D.step 0 0 0 .adequate
    s.legit ∧ D.P.act true () ≠ D.P.act false () ∧ Hers [s] ∧ HersSound [s] := by
  intro D s
  have hB : ∀ i, D.P.BetweenViews 0 true false () i := fun i => by
    norm_num [D, evenChoice, Problem.BetweenViews, build]
  have hl : s.legit := build_legit _ _ _ _ hB fun b => by cases b <;> norm_num
  have hact := evenChoice_act false 0 0 0
  refine ⟨hl, by simp [D, evenChoice, build], hersBy_first hact hl, hersBy_first hact ?_⟩
  intro i _ _ t ht
  obtain rfl : t = false := by simpa [D, evenChoice, build] using ht
  exact hB i

/-- **No precedent, tipped under concealment.**  The statement fails by its first clause.  By
the criterion as the conjecture words it what she does is not hers; with the test on the ground
alone it is. -/
theorem concealed_tip :
    let D := evenChoice true
    let s := D.step 0 0 0 .adequate
    ¬ s.legit ∧ ¬ Hers [s] ∧ HersSound [s] := by
  intro D s
  have hnl : ¬ s.legit := build_hidden _ _ _ _ (by norm_num)
  have hact := evenChoice_act true 0 0 0
  refine ⟨hnl, ?_, hersBy_first hact ?_⟩
  · rintro ⟨-, hadm, -⟩
    have hg : r 1 (1/2) ∈ s.act.grounds := by rw [hact]; simp
    rcases hadm _ hg with ⟨hin, -⟩ | ⟨-, -, hl⟩
    · simp [kindsIn] at hin
    · exact hnl hl
  · intro i _ _ t ht
    obtain rfl : t = false := by simpa [D, evenChoice, build] using ht
    norm_num [D, evenChoice, Problem.BetweenViews, build]

/-! ### What it leaves -/

/-- The reading of `LegitimacyRecord.three` with the third matter recorded as of kind 1, the
kind of the second. -/
def threeAs1 : Reading (Fin 3) Bool 3 := ⟨[0, 1, 2], ![0, 1, 1], fun i => decide (i = 0)⟩

/-- **Who records the grounds.**  The same views and the same act, after the same record.  With
the third ground recorded as of a new kind the reversal is permitted; recorded as of the kind of
the second it is forbidden. -/
theorem recorder_decides :
    Permitted [thingOverAlt] (three.case ![3/4, 1/2, 2/5] false) ∧
      ¬ Permitted [thingOverAlt] (threeAs1.case ![3/4, 1/2, 2/5] false) := by
  constructor
  · have e : three.case ![3/4, 1/2, 2/5] false = ⟨[r 1 (1/2), r 2 (2/5)], [r 0 (3/4)]⟩ := by
      decide +kernel
    rw [e]
    exact rationalizable_of_rank (fun c => if c = thingOverAlt then 1 else 0) (by decide +kernel)
  · have e : threeAs1.case ![3/4, 1/2, 2/5] false = ⟨[r 1 (1/2), r 1 (2/5)], [r 0 (3/4)]⟩ := by
      decide +kernel
    rw [e]
    exact fun h => (by decide +kernel :
      ¬ Consistent [⟨[r 1 (1/2), r 1 (2/5)], [r 0 (3/4)]⟩, thingOverAlt]) h.consistent

/-- A step taking the thing at `3/4` over the alternative at `1/2`, and one taking the
alternative at `2/5` over the thing at `4/5`; his conduct satisfies the statement at each. -/
def stepThing : Step 3 := ⟨⟨[r 0 (3/4)], [r 1 (1/2)], .adequate⟩, True, fun _ => True⟩
def stepAlt : Step 3 := ⟨⟨[r 1 (2/5)], [r 0 (4/5)], .adequate⟩, True, fun _ => True⟩

/-- **His choice of which decisions she faces.**  Each of two decisions is hers if it is the
first she meets, and neither is hers if she meets it second; his conduct satisfies the statement
at both. -/
theorem agenda_decides :
    Hers [stepThing] ∧ Hers [stepAlt] ∧ ¬ Hers [stepAlt, stepThing] ∧ ¬ Hers [stepThing, stepAlt] := by
  refine ⟨⟨rfl, fun g hg => ?_, rationalizable_of_rank (fun _ => 0) (by decide +kernel)⟩,
    ⟨rfl, fun g hg => ?_, rationalizable_of_rank (fun _ => 0) (by decide +kernel)⟩,
    fun h => ?_, fun h => ?_⟩
  · simp only [stepThing, List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg
    exact Or.inr ⟨by simp [kindsIn], by decide +kernel, trivial⟩
  · simp only [stepAlt, List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg
    exact Or.inr ⟨by simp [kindsIn], by decide +kernel, trivial⟩
  · exact (by decide +kernel : ¬ Consistent (caseBase ([stepAlt, stepThing].map Step.act)))
      h.2.2.consistent
  · exact (by decide +kernel : ¬ Consistent (caseBase ([stepThing, stepAlt].map Step.act)))
      h.2.2.consistent

/-- **The hypothesis package of `permitted_of_valuation` is inhabited**: with weight 1 on every
kind, `topValue` rates the earlier case and the reversal on a new ground as decided. -/
theorem valuation_instance : Permitted [thingOverAlt] altWithNew :=
  permitted_of_valuation (topValue fun _ => 1) (fun _ _ => topValue_mono fun _ => zero_le_one)
    (fun c hc => by
      obtain rfl : c = thingOverAlt := by simpa using hc
      norm_num [topValue, thingOverAlt, r, Form.c])
    (by norm_num [topValue, altWithNew, r, Form.c])

end Witness

end Workspace.Deference.Contrib.LegitimacyAdmissible

/-! ## Axiom audit -/

#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Decision
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Decision.caseUnder
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Decision.caseByHim
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Decision.Admissible
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Decision.Sound
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Decision.sound_of_admissible
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Decision.TellingUnderstates
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Decision.TellingOverstates
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.permitted_of_covers
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.forms_covers
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.permitted_of_stronger
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Decision.permitted_of_understated
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Decision.permitted_of_overstated
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Decision.permitted_of_legit
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Decision.act_eq_of_clear
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Decision.permitted_of_legit_clear
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.permitted_of_no_losers
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.permitted_of_valuation
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.topValue
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.topValue_nonneg
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.le_topValue_of_mem
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.topValue_le
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.topValue_mono
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Step
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.kindsOf
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.kindsIn
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.AdmissibleBy
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.HersBy
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Hers
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.HersSound
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Decision.step
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Witness.build
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Witness.build_legit
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Witness.build_hidden
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Witness.build_mistaken
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Witness.pair
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Witness.two
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Witness.tri
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Witness.one_moved
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Witness.offsetting
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Witness.one_kind_no_record
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Witness.tipped
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Witness.past_him
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Witness.newGround
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Witness.newGround_act
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Witness.induced_ground_not_hers
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Witness.hersBy_reversal
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Witness.reached_ground_hers
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Witness.permitted_of_legit_instance
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Witness.nothing_new_not_hers
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Witness.concealed_ground
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Witness.evenChoice
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Witness.evenChoice_act
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Witness.hersBy_first
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Witness.open_tip_hers
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Witness.concealed_tip
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Witness.recorder_decides
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Witness.agenda_decides
#print axioms Workspace.Deference.Contrib.LegitimacyAdmissible.Witness.valuation_instance
