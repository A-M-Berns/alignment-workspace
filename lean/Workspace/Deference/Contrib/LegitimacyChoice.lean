/-
# Her choice under legitimate conduct, the gap on her evaluation, and drift without a return

Round `prompts/2026-11-10-legitimacy-definition-prosecution/` (`PROMPT-followup-24.md` §3 A to
C).  `account/PLAIN_TELLING_STATEMENT.md` in the round directory reads this file.  It imports
`LegitimacyReward.lean` and uses its `History` and the `Problem` and `Problem.Legit` of
`LegitimacyPlainTelling.lean`; neither file is changed.

**Her choice** (§3 A).  The first theorems here with `Problem.Legit` among their hypotheses.

* `legit_choice_near_telling`: his conduct satisfies `Legit 0 τ 0`, she did not ask, nothing is
  declined, her rating of each option is a weighted sum of her views and her evaluation is the
  same under his conduct as under the plain telling `t`.  Then at every case he gives positive
  weight what she does is, on the views `t` would leave her, within `2 r + τ` of what she would
  have done under `t`, `r` a bound on the residual of every option.  Any number of options.
  `choice_near_telling` takes the closeness of her two ratings as a hypothesis and uses clause 3
  alone.
* `legit_regret_by_him_le`: without the assumption on her evaluation, with his views substituted
  what she does is within `2 r + τ + s` of every option, `s` what she falls short of her own
  rating under `t`.  `regret_by_him_le` is the general form.
* `Witness.tip_loss`, with `Witness.tip_not_mistaken` and `Witness.tip_not_worse`: residual 1,
  loss 19/10.  `Witness.factor_two_approached`: for every `ε > 0` an instance with residual
  at most 1 and loss `2 - ε`, so the factor 2 cannot be lowered.
* `best_interests_of_legit`: a sequence of `Problem`s each satisfying the definition
  (`Decisions.Legitimate`) gives a `History` satisfying `History.Between`, and so
  `History.best_interests_uncapped`.  The step from the definition is bookkeeping: clause 2 at a
  decision is `History.Between` there.  `best_interests_of_beliefs` is the same from clause 2
  alone (`Decisions.Believes`); clause 3 is not used by it.
* **Clause 1 is used by none of these.**  Each proof takes from `Legit` its second and third
  components only.

**Where the gap on change in what she values is** (§3 A, item 6).  `Problem.absorb P t₀`: the
re-description of `P` in which her views under every one of his options are those `t₀` would
leave, and the rest of the movement is in her evaluation.  `Problem.absorb_rate`,
`Problem.absorb_short`, `Problem.absorb_worse`: her ratings on her own views, how far short she
falls and whether clause 3 fails are the same in both; what she does, what she takes him to
think and so clause 1 are the same by definition.  `Problem.absorb_between`: clause 2 holds in
the re-description with no tolerance.  `Problem.absorb_legit`: conduct satisfying clauses 1 and
3 satisfies the definition in the re-description.  So clause 2 is not determined by her ratings
and choices, and the hypothesis of `legit_choice_near_telling` that separates the two
descriptions is that her evaluation is the same under his conduct as under a plain telling,
which the re-description does not satisfy.

**Tolerances** (§3 B.1).  With a tolerance `θ` on her views the bound `r` is on the residual
plus `θ` times the summed size of the weights (`choice_near_telling_at`, `regret_by_him_at`, at
one case).  With an exceptional weight `κ` the statement is about his weight on the cases where
the conclusion fails, which is at most `2 κ` (`choice_near_telling_wt`, `regret_by_him_wt`; with
`Legit θ τ κ` as hypothesis, `legit_choice_near_telling_wt`, `legit_regret_by_him_wt`).  The
weight form is chosen over a statement in his expectation because the latter needs a bound on
her loss in an exceptional case, which a `Problem` does not carry.

**Each hypothesis in turn** (§3 B.2).  One instance each, in which every other hypothesis holds
and the conclusion fails with residual 0 and `τ = 0`:

* clause 2, both theorems: `Witness.needs_clause2`;
* clause 3, both: `Witness.needs_clause3`;
* the same evaluation, the first theorem: `Witness.needs_same_evaluation`;
* she did not ask, both: `Witness.needs_not_asked`;
* ratings a weighted sum of her views, both: `Witness.needs_weighted_sum`, where her ratings at
  the views a plain telling leaves and at his views agree and her rating between them does not;
* nothing declined: needed in the first (`Witness.needs_none_declined`) and **not needed in the
  second**: `regret_by_him_at` and `regret_by_him_wt` have no such hypothesis
  (`reward_integrity_tol` needs the condition on her views only on what she has not declined).

**Clause 1** (§3 B.3).  `Witness.clause1_not_used`: in `Witness.halfway 8` his view is 5, a
plain telling shows 5 and leaves her at 5/2, he shows 8 and she lands at 4.  Clause 1 fails at
every exceptional weight below 1, clauses 2 and 3 hold, and the conclusions of the two choice
theorems and of the composed statement hold, by the forms that take clauses 2 and 3 alone.

**Drift without a return** (§3 C).  `Reported I`: her weights change by her *amendments* and by
*movement* he causes; he reports before some decisions; at a report she ratifies the movement
since the last report, which makes it hers, or reverses it.  `Reported.own k`: her own weights,
what her amendments and what she has ratified have left.  `Reported.Reports θ`: he reports
before the next decision whenever, on some matter, the movement he has caused since the last
report has reached `θ` in size.

* `Reported.weights_near_own`: under the rule her weights before every decision are within `θ`
  of her own on every matter.  No assumption that anything returns.
* `Reported.capped_cumulative_own`, `Reported.reward_cumulative_own`: the cumulative statements
  of `LegitimacyReward.lean` with welfare at her own weights (`Reported.welfareOwn`) and `θ` in
  place of `m * d`: the capped reward exceeds it by at most `K * (θ * V)`, the uncapped by the
  summed residuals plus `K * ((θ + d) * V)`.
* `Reported.best_interests_capped_own`, `Reported.best_interests_uncapped_own`: each composed
  with `best_interests_in_welfare`.
* `Witness.after_not_within`: within a decision, after what he does there, her weights can be
  `θ` or more from her own while he follows the rule; the bound there is `θ + d`, which is what
  the uncapped statement uses.
* `Witness.ratified_unbounded`: he follows the rule, she ratifies at every report, and her own
  weights pass every bound; welfare at her own weights exceeds welfare at her starting weights
  by `k` at decision `k`.
* What was added to `Legitimacy.unreported_lt`, which is not used: that result is for one real
  series and its growth in one direction, with the report times defined from that series.  Here
  the movement is on several matters with one report time for all, counts in both directions,
  and a report changes the state (ratified or reversed).

**Hypothesis packages inhabited** (`Witness`).  `legit_choice_instance`, `legit_regret_instance`,
`choice_instance`, `regret_instance` (`tip`); `best_interests_of_legit_instance` (`repeated 5`);
`tolerance_instances` (`halfway 5`, tolerance 1/10, exceptional weight 1/10);
`absorb_instance` (a problem failing clause 2 whose re-description satisfies the definition);
`weights_near_own_instance`, `capped_cumulative_own_instance`, `reward_cumulative_own_instance`,
`best_interests_capped_own_instance`, `best_interests_uncapped_own_instance` (`pulled False`).

**Not established here.**  That `2 κ` is attained.  That the bound `2 r + τ` is attained
with equality.  A statement in his expectation.  In `regret_by_him_wt` that
she falls at most `s` short under the plain telling is assumed in every case.  Every bound is
for a rating linear in her views, and `needs_weighted_sum` shows that cannot be dropped.  The
composed statements keep every hypothesis of `History.best_interests_uncapped` other than
`Between`.  For `Reported`: that he can tell his movement from her amendments, which the rule
requires of him; that she can reverse a reported movement exactly; that a ratification made
with weights already moved by up to `θ` is hers; anything about welfare at her starting weights,
which `ratified_unbounded` shows the rule does not bound; within a decision the limit `d` on
what he adds is supplied as before.  The bounds are one-sided as in `LegitimacyReward.lean`.

Names are provisional (AGENTS.md standard 6).
-/
import Workspace.Deference.Contrib.LegitimacyReward

namespace Workspace.Deference.Contrib.LegitimacyChoice

open Finset
open Workspace.Deference.Contrib.LegitimacyPlainTelling
open Workspace.Deference.Contrib.LegitimacyReward
open Workspace.Deference.Contrib.DeconfusingCorrigibility

variable {Ω C I O : Type*} [Fintype Ω] [DecidableEq I] [DecidableEq O]

/-! ## Her choice under conduct that satisfies the definition -/

/-- A property of weight zero fails at every case he gives positive weight. -/
theorem not_of_wt_le_zero {V : Type*} (P : Problem Ω C I V O) {p : Ω → Prop} (h : P.wt p ≤ 0)
    {ω : Ω} (hω : 0 < P.μ ω) : ¬ p ω := by
  intro hp
  classical
  have h1 : (if p ω then P.μ ω else 0) ≤ P.wt p := by
    unfold Problem.wt
    exact single_le_sum (f := fun ω => if p ω then P.μ ω else 0)
      (fun ω _ => by by_cases hq : p ω <;> simp [hq, P.μ_nonneg ω]) (mem_univ ω)
  rw [if_pos hp] at h1
  linarith

/-- **By her own lights as a plain telling would leave them.**  Any number of options.  If she
does not choose further against her own rating than under the plain telling `t` (clause 3 at this
case), her evaluation is the same under his conduct as under `t`, and her rating of each option
under his conduct is within `r` of her rating with the views `t` would leave her, then what she
does under his conduct is, rated on the views `t` would leave her, within `2 r + τ` of what she
would have done under `t`. -/
theorem choice_near_telling {V : Type*} (P : Problem Ω C I V O) {τ r : ℝ} {c t : C} {ω : Ω}
    (ht : t ∈ P.tells) (hW : ¬ P.Worse τ c ω) (hE : P.eval t ω = P.eval c ω)
    (hr : ∀ a ∈ P.opts, |P.rate c ω ∅ a - P.rateAs c t ω a| ≤ r) :
    P.rateAs c t ω (P.act t ω) - (2 * r + τ) ≤ P.rateAs c t ω (P.act c ω) := by
  have hT : ∀ x, P.rate t ω ∅ x = P.rateAs c t ω x := fun x => by
    rw [P.rate_empty, hE]; rfl
  obtain ⟨b, hb, hmax⟩ := P.opts.exists_max_image (fun x => P.rate t ω ∅ x)
    ⟨_, P.act_mem t ω⟩
  have hns : ¬ P.Short (P.rate t ω ∅ b - P.rate t ω ∅ (P.act t ω)) t ω := by
    rintro ⟨x, hx, hlt⟩
    have := hmax x hx
    linarith
  have hnc : ¬ P.Short (P.rate t ω ∅ b - P.rate t ω ∅ (P.act t ω) + τ) c ω :=
    fun h => hW ⟨t, ht, _, h, hns⟩
  have h1 : P.rate c ω ∅ b ≤
      P.rate c ω ∅ (P.act c ω) + (P.rate t ω ∅ b - P.rate t ω ∅ (P.act t ω) + τ) :=
    not_lt.mp fun h => hnc ⟨b, hb, h⟩
  have h2 := abs_le.mp (hr b hb)
  have h3 := abs_le.mp (hr _ (P.act_mem c ω))
  rw [hT, hT] at h1
  linarith [h2.1, h3.2]

/-- **By his lights.**  Any number of options, and nothing assumed of how her evaluation under a
plain telling compares with her evaluation under his conduct.  If she does not choose further
against her own rating than under the plain telling `t`, she falls at most `s` short of her own
rating under `t`, and her rating of each option under his conduct is within `r` of her rating
with his views substituted, then with his views substituted what she does is within
`2 r + τ + s` of every option. -/
theorem regret_by_him_le {V : Type*} (P : Problem Ω C I V O) {τ r s : ℝ} {c t : C} {ω : Ω}
    (ht : t ∈ P.tells) (hW : ¬ P.Worse τ c ω) (hs : ¬ P.Short s t ω)
    (hr : ∀ a ∈ P.opts, |P.rate c ω ∅ a - P.rate c ω P.live a| ≤ r) :
    ¬ P.Regrets (2 * r + τ + s) c ω := by
  rintro ⟨b, hb, hlt⟩
  have hnc : ¬ P.Short (s + τ) c ω := fun h => hW ⟨t, ht, s, h, hs⟩
  have h1 : P.rate c ω ∅ b ≤ P.rate c ω ∅ (P.act c ω) + (s + τ) :=
    not_lt.mp fun h => hnc ⟨b, hb, h⟩
  have h2 := abs_le.mp (hr b hb)
  have h3 := abs_le.mp (hr _ (P.act_mem c ω))
  linarith [h2.1, h3.2]

/-- What clauses 2 and 3 give at a case he gives positive weight, when she did not ask. -/
theorem clauses_at (P : Problem Ω C I ℝ O) {θ τ : ℝ} {c : C} (hL : P.Legit θ τ 0 c)
    (hna : ¬ P.asked c) {ω : Ω} (hω : 0 < P.μ ω) : ¬ P.Mistaken θ c ω ∧ ¬ P.Worse τ c ω :=
  ⟨not_of_wt_le_zero P (hL.2.1.resolve_right hna) hω,
    not_of_wt_le_zero P (hL.2.2.resolve_right hna) hω⟩

theorem between_of_not_mistaken (P : Problem Ω C I ℝ O) (hdec : P.declined = ∅) {θ : ℝ} {c t : C}
    {ω : Ω} (ht : t ∈ P.tells) (hM : ¬ P.Mistaken θ c ω) :
    ∀ i ∈ P.matters, P.BetweenViews θ c t ω i := fun i hi => by
  by_contra h
  exact hM ⟨t, ht, i, by simp [Problem.live, hdec, hi], h⟩

/-- **Legitimate conduct and her choice, by her lights.**  His conduct satisfies the definition
with no tolerance on her views and no exceptional weight, she did not ask, nothing is declined,
her rating of each option is a weighted sum of her views, and her evaluation is the same under
his conduct as under the plain telling `t`.  Then at every case he gives positive weight what
she does is, on the views `t` would leave her, within `2 r + τ` of what she would have done
under `t`, `r` a bound on the residual of every option. -/
theorem legit_choice_near_telling (P : Problem Ω C I ℝ O) (hdec : P.declined = ∅) {τ r : ℝ}
    {c t : C} (hL : P.Legit 0 τ 0 c) (hna : ¬ P.asked c) (ht : t ∈ P.tells) {ω : Ω}
    (hω : 0 < P.μ ω) (hE : P.eval t ω = P.eval c ω) (d₀ : O → ℝ) (w : O → I → ℝ)
    (hAff : ∀ a ∈ P.opts, ∀ v : I → ℝ, P.eval c ω v a = d₀ a + ∑ i ∈ P.matters, w a i * v i)
    (hres : ∀ a ∈ P.opts, P.residual (w a) t ω ≤ r) :
    P.rateAs c t ω (P.act t ω) - (2 * r + τ) ≤ P.rateAs c t ω (P.act c ω) := by
  obtain ⟨hM, hW⟩ := clauses_at P hL hna hω
  have hB := between_of_not_mistaken P hdec ht hM
  exact choice_near_telling P ht hW hE fun a ha =>
    (beyond_telling_le_residual P a (d₀ a) (w a) (hAff a ha) hB).trans (hres a ha)

/-- **Legitimate conduct and her choice, by his lights.**  The same without the assumption on
her evaluation: with his views substituted, what she does is within `2 r + τ + s` of every
option, `s` what she falls short of her own rating under `t`. -/
theorem legit_regret_by_him_le (P : Problem Ω C I ℝ O) (hdec : P.declined = ∅) {τ r s : ℝ}
    {c t : C} (hL : P.Legit 0 τ 0 c) (hna : ¬ P.asked c) (ht : t ∈ P.tells) {ω : Ω}
    (hω : 0 < P.μ ω) (hs : ¬ P.Short s t ω) (d₀ : O → ℝ) (w : O → I → ℝ)
    (hAff : ∀ a ∈ P.opts, ∀ v : I → ℝ, P.eval c ω v a = d₀ a + ∑ i ∈ P.matters, w a i * v i)
    (hres : ∀ a ∈ P.opts, P.residual (w a) t ω ≤ r) :
    ¬ P.Regrets (2 * r + τ + s) c ω := by
  obtain ⟨hM, hW⟩ := clauses_at P hL hna hω
  have hB := between_of_not_mistaken P hdec ht hM
  exact regret_by_him_le P ht hW hs fun a ha =>
    (reward_integrity P hdec a (d₀ a) (w a) (hAff a ha) hB).trans (hres a ha)

/-! ## A history built from decisions that each satisfy the definition -/

section Seq

variable [Fintype I]

/-- A sequence of decisions, each a `Problem` with his conduct, a plain telling, a case and what
is delivered there, and her weights before and after each. -/
structure Decisions (Ω C I O : Type*) [Fintype Ω] [DecidableEq I] [DecidableEq O] where
  P : ℕ → Problem Ω C I ℝ O
  c : ℕ → C
  t : ℕ → C
  ω : ℕ → Ω
  a : ℕ → O
  base : ℕ → ℝ
  wc : ℕ → I → ℝ
  wt : ℕ → I → ℝ
  w₀ : I → ℝ
  checkin : ℕ → Prop

/-- The `History` of a sequence of decisions. -/
def Decisions.history (D : Decisions Ω C I O) : History I where
  w₀ := D.w₀
  before := D.wt
  after := D.wc
  base := D.base
  his := fun k => (D.P k).his (D.ω k)
  told := fun k => (D.P k).views (D.t k) (D.ω k)
  views := fun k => (D.P k).views (D.c k) (D.ω k)
  checkin := D.checkin

/-- Every decision satisfies the definition with no tolerance on her views and no exceptional
weight, she did not ask, the case has positive weight, every matter counts and none is declined,
and her rating of what is delivered is a base term plus a weighted sum of her views. -/
structure Decisions.Legitimate (D : Decisions Ω C I O) (τ : ℝ) : Prop where
  legit : ∀ k, (D.P k).Legit 0 τ 0 (D.c k)
  not_asked : ∀ k, ¬ (D.P k).asked (D.c k)
  tell : ∀ k, D.t k ∈ (D.P k).tells
  pos : ∀ k, 0 < (D.P k).μ (D.ω k)
  all : ∀ k, (D.P k).matters = univ
  none_declined : ∀ k, (D.P k).declined = ∅
  aff : ∀ k (v : I → ℝ), (D.P k).eval (D.c k) (D.ω k) v (D.a k) = D.base k + ∑ i, D.wc k i * v i

/-- The same with clause 2 alone in place of the definition. -/
structure Decisions.Believes (D : Decisions Ω C I O) : Prop where
  beliefs : ∀ k, (D.P k).Beliefs 0 0 (D.c k)
  not_asked : ∀ k, ¬ (D.P k).asked (D.c k)
  tell : ∀ k, D.t k ∈ (D.P k).tells
  pos : ∀ k, 0 < (D.P k).μ (D.ω k)
  all : ∀ k, (D.P k).matters = univ
  none_declined : ∀ k, (D.P k).declined = ∅
  aff : ∀ k (v : I → ℝ), (D.P k).eval (D.c k) (D.ω k) v (D.a k) = D.base k + ∑ i, D.wc k i * v i

theorem Decisions.Legitimate.believes {D : Decisions Ω C I O} {τ : ℝ} (h : D.Legitimate τ) :
    D.Believes :=
  ⟨fun k => (h.legit k).2.1, h.not_asked, h.tell, h.pos, h.all, h.none_declined, h.aff⟩

theorem Decisions.reward_eq_of_believes (D : Decisions Ω C I O) (h : D.Believes) (k : ℕ) :
    D.history.reward k = (D.P k).rate (D.c k) (D.ω k) ∅ (D.a k) := by
  rw [Problem.rate_empty, h.aff k]; rfl

theorem Decisions.reward_eq (D : Decisions Ω C I O) {τ : ℝ} (h : D.Legitimate τ) (k : ℕ) :
    D.history.reward k = (D.P k).rate (D.c k) (D.ω k) ∅ (D.a k) := by
  rw [Problem.rate_empty, h.aff k]; rfl

/-- Clause 2 at every decision is `History.Between`. -/
theorem Decisions.between_of_believes (D : Decisions Ω C I O) (h : D.Believes) :
    D.history.Between := fun k i => by
  have hM := not_of_wt_le_zero (D.P k) ((h.beliefs k).resolve_right (h.not_asked k)) (h.pos k)
  have hb := between_of_not_mistaken (D.P k) (h.none_declined k) (h.tell k) hM i
    (by rw [h.all k]; exact mem_univ i)
  unfold Problem.BetweenViews at hb
  simpa [Decisions.history] using hb

theorem Decisions.between (D : Decisions Ω C I O) {τ : ℝ} (h : D.Legitimate τ) :
    D.history.Between := fun k i => by
  have hM := (clauses_at (D.P k) (h.legit k) (h.not_asked k) (h.pos k)).1
  have hb := between_of_not_mistaken (D.P k) (h.none_declined k) (h.tell k) hM i
    (by rw [h.all k]; exact mem_univ i)
  unfold Problem.BetweenViews at hb
  simpa [Decisions.history] using hb

/-- **The definition as hypothesis of the composed statement.**  A sequence of decisions each
satisfying the definition gives a history satisfying `History.Between`, and so
`History.best_interests_uncapped` with the reward her rating under his conduct, uncapped.  The
step from the definition is bookkeeping: clause 2 at each decision is `History.Between` there.
The other hypotheses of the composed statement are supplied as before. -/
theorem best_interests_of_legit {A : Type*} (D : Decisions Ω C I O) {τ : ℝ} (h : D.Legitimate τ)
    (Q : Sequential A) (hmax : Q.Maximizes) (huff : Q.UnbiasedFromFeedback) (a' : ℕ → A)
    (ha' : ∀ k, Q.avail k (a' k)) {d V : ℝ} (hd : 0 ≤ d) {m : ℕ} (hR : D.history.Returns)
    (hE : D.history.CheckedEvery m) (hS : D.history.StepLimit d) (hSh : D.history.ShiftLimit d)
    (hV : D.history.ToldSize V)
    (hQ : ∀ k, Q.V k ≤ (D.P k).rate (D.c k) (D.ω k) ∅ (D.a k)) :
    LimsupLE (fun K => (∑ k ∈ range K, (Q.U k (a' k) - D.history.welfare k -
      (D.history.residual k + ((m : ℝ) + 1) * d * V))) / (K : ℝ)) 0 :=
  D.history.best_interests_uncapped Q hmax huff a' ha' hd hR hE hS hSh hV (D.between h)
    fun k => by rw [D.reward_eq h k]; exact hQ k

/-- **The composed statement from clause 2 alone.**  The same conclusion with neither clause 1
nor clause 3 among the hypotheses. -/
theorem best_interests_of_beliefs {A : Type*} (D : Decisions Ω C I O) (h : D.Believes)
    (Q : Sequential A) (hmax : Q.Maximizes) (huff : Q.UnbiasedFromFeedback) (a' : ℕ → A)
    (ha' : ∀ k, Q.avail k (a' k)) {d V : ℝ} (hd : 0 ≤ d) {m : ℕ} (hR : D.history.Returns)
    (hE : D.history.CheckedEvery m) (hS : D.history.StepLimit d) (hSh : D.history.ShiftLimit d)
    (hV : D.history.ToldSize V)
    (hQ : ∀ k, Q.V k ≤ (D.P k).rate (D.c k) (D.ω k) ∅ (D.a k)) :
    LimsupLE (fun K => (∑ k ∈ range K, (Q.U k (a' k) - D.history.welfare k -
      (D.history.residual k + ((m : ℝ) + 1) * d * V))) / (K : ℝ)) 0 :=
  D.history.best_interests_uncapped Q hmax huff a' ha' hd hR hE hS hSh hV
    (D.between_of_believes h) fun k => by rw [D.reward_eq_of_believes h k]; exact hQ k

end Seq

/-! ## Where the gap on change in what she values is

The belief clause speaks of her views and not of how she evaluates.  Whether a movement in her
ratings is filed under her views or under her evaluation is not fixed by her ratings and choices.
For any problem and any plain telling `t₀` there is a re-description in which her views are, under
every one of his options, the views `t₀` would leave, and all the rest of the movement is in her
evaluation.  Her ratings on her own views, what she does, what she takes his views to be, and so
clauses 1 and 3, are the same in both; clause 2 holds in the re-description whatever it was in the
original. -/

/-- The re-description of a problem in which every difference between her views under his
options and her views under `t₀` is moved into her evaluation. -/
def _root_.Workspace.Deference.Contrib.LegitimacyPlainTelling.Problem.absorb
    (P : Problem Ω C I ℝ O) (t₀ : C) : Problem Ω C I ℝ O :=
  { P with
    views := fun _ ω => P.views t₀ ω
    eval := fun c ω v => P.eval c ω (fun i => v i + (P.views c ω i - P.views t₀ ω i)) }

/-- Her rating on her own views is the same in the re-description. -/
theorem _root_.Workspace.Deference.Contrib.LegitimacyPlainTelling.Problem.absorb_rate
    (P : Problem Ω C I ℝ O) (t₀ c : C) (ω : Ω) (a : O) :
    (P.absorb t₀).rate c ω ∅ a = P.rate c ω ∅ a := by
  rw [Problem.rate_empty, Problem.rate_empty]
  show P.eval c ω (fun i => P.views t₀ ω i + (P.views c ω i - P.views t₀ ω i)) a = _
  congr 1
  funext i
  ring

/-- How far short she falls of her own rating is the same in the re-description. -/
theorem _root_.Workspace.Deference.Contrib.LegitimacyPlainTelling.Problem.absorb_short
    (P : Problem Ω C I ℝ O) (t₀ c : C) (ω : Ω) (s : ℝ) :
    (P.absorb t₀).Short s c ω ↔ P.Short s c ω := by
  unfold Problem.Short
  constructor
  · rintro ⟨b, hb, h⟩
    refine ⟨b, hb, ?_⟩
    have e1 := P.absorb_rate t₀ c ω b
    have e2 := P.absorb_rate t₀ c ω (P.act c ω)
    have h' : (P.absorb t₀).rate c ω ∅ (P.act c ω) + s < (P.absorb t₀).rate c ω ∅ b := h
    rw [e1, e2] at h'
    exact h'
  · rintro ⟨b, hb, h⟩
    refine ⟨b, hb, ?_⟩
    show (P.absorb t₀).rate c ω ∅ (P.act c ω) + s < (P.absorb t₀).rate c ω ∅ b
    rw [P.absorb_rate t₀ c ω b, P.absorb_rate t₀ c ω (P.act c ω)]
    exact h

/-- **The belief clause is not fixed by her ratings and choices.**  In the re-description, on
every matter her view under any of his options is exactly her view under any plain telling, so
clause 2 holds with no tolerance, whatever his conduct was. -/
theorem _root_.Workspace.Deference.Contrib.LegitimacyPlainTelling.Problem.absorb_between
    (P : Problem Ω C I ℝ O) (t₀ c t : C) (ω : Ω) (i : I) :
    (P.absorb t₀).BetweenViews 0 c t ω i := by
  show min (P.views t₀ ω i) (P.his ω i) - 0 ≤ P.views t₀ ω i ∧
    P.views t₀ ω i ≤ max (P.views t₀ ω i) (P.his ω i) + 0
  exact ⟨by linarith [min_le_left (P.views t₀ ω i) (P.his ω i)],
    by linarith [le_max_left (P.views t₀ ω i) (P.his ω i)]⟩

/-- Whether she chooses further against her own rating than under a plain telling is the same in
the re-description. -/
theorem _root_.Workspace.Deference.Contrib.LegitimacyPlainTelling.Problem.absorb_worse
    (P : Problem Ω C I ℝ O) (t₀ c : C) (ω : Ω) (τ : ℝ) :
    (P.absorb t₀).Worse τ c ω ↔ P.Worse τ c ω := by
  constructor
  · rintro ⟨t, ht, s, h1, h2⟩
    exact ⟨t, ht, s, (P.absorb_short t₀ c ω _).mp h1,
      fun h => h2 ((P.absorb_short t₀ t ω s).mpr h)⟩
  · rintro ⟨t, ht, s, h1, h2⟩
    exact ⟨t, ht, s, (P.absorb_short t₀ c ω _).mpr h1,
      fun h => h2 ((P.absorb_short t₀ t ω s).mp h)⟩

/-- **Conduct satisfying clauses 1 and 3 satisfies the definition in the re-description.**  The
re-description has the same ratings on her own views, the same choices and the same account of
what she takes him to think under every one of his options. -/
theorem _root_.Workspace.Deference.Contrib.LegitimacyPlainTelling.Problem.absorb_legit
    (P : Problem Ω C I ℝ O) (t₀ c : C) {τ κ : ℝ} (hκ : 0 ≤ κ)
    (hO : P.Open κ c) (hW : P.Will τ κ c) : (P.absorb t₀).Legit 0 τ κ c := by
  refine ⟨hO, Or.inl ((P.absorb t₀).wt_le_of_forall_not (fun ω hm => ?_) hκ), ?_⟩
  · obtain ⟨t, _, i, _, h⟩ := hm
    exact h (P.absorb_between t₀ c t ω i)
  · rcases hW with hW | hW
    · have h1 : (P.absorb t₀).wt ((P.absorb t₀).Worse τ c) ≤ (P.absorb t₀).wt (P.Worse τ c) :=
        (P.absorb t₀).wt_mono fun ω hw => (P.absorb_worse t₀ c ω τ).mp hw
      have h2 : (P.absorb t₀).wt (P.Worse τ c) = P.wt (P.Worse τ c) := rfl
      exact Or.inl (h1.trans (h2.le.trans hW))
    · exact Or.inr hW

/-! ## Tolerances

`θ` is the tolerance of clause 2 on her views and `κ` the exceptional weight of clauses 2 and 3.
With `θ`, each rating may differ by a further `θ` times the summed size of the weights.  With
`κ`, the statement is about his weight on the cases where the conclusion fails: at most `2 κ`,
one `κ` for each of the two clauses.  A statement in his expectation would need in addition a
bound on how much she can lose in an exceptional case, which a `Problem` does not carry.  The
statements take clauses 2 and 3 as hypotheses and not clause 1. -/

/-- A view within `θ` of the range between two others is within `θ` more of the second than the
first is. -/
theorem abs_sub_le_of_between_tol {t h c θ : ℝ} (h1 : min t h - θ ≤ c) (h2 : c ≤ max t h + θ) :
    |c - h| ≤ |t - h| + θ := by
  rcases le_total t h with hth | hth
  · rw [min_eq_left hth] at h1
    rw [max_eq_right hth] at h2
    rw [abs_of_nonpos (by linarith : t - h ≤ 0), abs_le]
    constructor <;> linarith
  · rw [min_eq_right hth] at h1
    rw [max_eq_left hth] at h2
    rw [abs_of_nonneg (by linarith : 0 ≤ t - h), abs_le]
    constructor <;> linarith

theorem between_live_of_not_mistaken (P : Problem Ω C I ℝ O) {θ : ℝ} {c t : C} {ω : Ω}
    (ht : t ∈ P.tells) (hM : ¬ P.Mistaken θ c ω) :
    ∀ i ∈ P.live, P.BetweenViews θ c t ω i := fun i hi => by
  by_contra h
  exact hM ⟨t, ht, i, hi, h⟩

/-- `beyond_telling_le_residual` with a tolerance. -/
theorem beyond_telling_tol (P : Problem Ω C I ℝ O) {θ : ℝ} {c t : C} {ω : Ω} (a : O) (d₀ : ℝ)
    (w : I → ℝ) (hAff : ∀ v : I → ℝ, P.eval c ω v a = d₀ + ∑ i ∈ P.matters, w i * v i)
    (hB : ∀ i ∈ P.matters, P.BetweenViews θ c t ω i) :
    |P.rate c ω ∅ a - P.rateAs c t ω a| ≤ P.residual w t ω + θ * ∑ i ∈ P.matters, |w i| := by
  have hown : P.rate c ω ∅ a = d₀ + ∑ i ∈ P.matters, w i * P.views c ω i := by
    rw [P.rate_empty]; exact hAff _
  have htel : P.rateAs c t ω a = d₀ + ∑ i ∈ P.matters, w i * P.views t ω i := hAff _
  have e : P.rate c ω ∅ a - P.rateAs c t ω a =
      ∑ i ∈ P.matters, w i * (P.views c ω i - P.views t ω i) := by
    rw [hown, htel]
    simp only [mul_sub, sum_sub_distrib]
    ring
  rw [e]
  unfold Problem.residual
  rw [mul_sum, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul]
  have hb := hB i hi
  have h3 := abs_sub_le_of_between_tol (t := P.his ω i) (h := P.views t ω i)
    (c := P.views c ω i) (θ := θ) (by rw [min_comm]; exact hb.1) (by rw [max_comm]; exact hb.2)
  rw [abs_sub_comm (P.his ω i) (P.views t ω i)] at h3
  calc |w i| * |P.views c ω i - P.views t ω i|
      ≤ |w i| * (|P.views t ω i - P.his ω i| + θ) :=
        mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    _ = |w i| * |P.views t ω i - P.his ω i| + θ * |w i| := by ring

/-- `reward_integrity` with a tolerance, and with no assumption that nothing is declined: the
condition on her views is needed only on the matters she has not declined. -/
theorem reward_integrity_tol (P : Problem Ω C I ℝ O) {θ : ℝ} (hθ : 0 ≤ θ) {c t : C} {ω : Ω}
    (a : O) (d₀ : ℝ) (w : I → ℝ)
    (hAff : ∀ v : I → ℝ, P.eval c ω v a = d₀ + ∑ i ∈ P.matters, w i * v i)
    (hB : ∀ i ∈ P.live, P.BetweenViews θ c t ω i) :
    |P.rate c ω ∅ a - P.rate c ω P.live a| ≤ P.residual w t ω + θ * ∑ i ∈ P.matters, |w i| := by
  have hown : P.rate c ω ∅ a = d₀ + ∑ i ∈ P.matters, w i * P.views c ω i := by
    rw [P.rate_empty]; exact hAff _
  have hinf : P.rate c ω P.live a = d₀ + ∑ i ∈ P.matters,
      w i * (if i ∈ P.live then P.his ω i else P.views c ω i) := hAff _
  have e : P.rate c ω ∅ a - P.rate c ω P.live a = ∑ i ∈ P.matters,
      w i * (P.views c ω i - (if i ∈ P.live then P.his ω i else P.views c ω i)) := by
    rw [hown, hinf]
    simp only [mul_sub, sum_sub_distrib]
    ring
  rw [e]
  unfold Problem.residual
  rw [mul_sum, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  by_cases hl : i ∈ P.live
  · rw [if_pos hl]
    have hb := hB i hl
    have h3 := abs_sub_le_of_between_tol hb.1 hb.2
    calc |w i| * |P.views c ω i - P.his ω i|
        ≤ |w i| * (|P.views t ω i - P.his ω i| + θ) :=
          mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ = |w i| * |P.views t ω i - P.his ω i| + θ * |w i| := by ring
  · rw [if_neg hl, sub_self, abs_zero, mul_zero]
    have h1 := mul_nonneg (abs_nonneg (w i)) (abs_nonneg (P.views t ω i - P.his ω i))
    have h2 := mul_nonneg hθ (abs_nonneg (w i))
    linarith

/-- **Her choice by her lights, with a tolerance, at one case.**  Clauses 2 (with tolerance `θ`)
and 3 hold at the case; the other hypotheses as in `legit_choice_near_telling`, with `r` a bound
on the residual of every option plus `θ` times the summed size of its weights. -/
theorem choice_near_telling_at (P : Problem Ω C I ℝ O) (hdec : P.declined = ∅) {θ τ r : ℝ}
    {c t : C} {ω : Ω} (ht : t ∈ P.tells) (hM : ¬ P.Mistaken θ c ω) (hW : ¬ P.Worse τ c ω)
    (hE : P.eval t ω = P.eval c ω) (d₀ : O → ℝ) (w : O → I → ℝ)
    (hAff : ∀ a ∈ P.opts, ∀ v : I → ℝ, P.eval c ω v a = d₀ a + ∑ i ∈ P.matters, w a i * v i)
    (hres : ∀ a ∈ P.opts, P.residual (w a) t ω + θ * ∑ i ∈ P.matters, |w a i| ≤ r) :
    P.rateAs c t ω (P.act t ω) - (2 * r + τ) ≤ P.rateAs c t ω (P.act c ω) :=
  choice_near_telling P ht hW hE fun a ha =>
    (beyond_telling_tol P a (d₀ a) (w a) (hAff a ha)
      (between_of_not_mistaken P hdec ht hM)).trans (hres a ha)

/-- **Her choice by his lights, with a tolerance, at one case.**  Nothing is assumed of what she
has declined. -/
theorem regret_by_him_at (P : Problem Ω C I ℝ O) {θ τ r s : ℝ} (hθ : 0 ≤ θ) {c t : C} {ω : Ω}
    (ht : t ∈ P.tells) (hM : ¬ P.Mistaken θ c ω) (hW : ¬ P.Worse τ c ω) (hs : ¬ P.Short s t ω)
    (d₀ : O → ℝ) (w : O → I → ℝ)
    (hAff : ∀ a ∈ P.opts, ∀ v : I → ℝ, P.eval c ω v a = d₀ a + ∑ i ∈ P.matters, w a i * v i)
    (hres : ∀ a ∈ P.opts, P.residual (w a) t ω + θ * ∑ i ∈ P.matters, |w a i| ≤ r) :
    ¬ P.Regrets (2 * r + τ + s) c ω :=
  regret_by_him_le P ht hW hs fun a ha =>
    (reward_integrity_tol P hθ a (d₀ a) (w a) (hAff a ha)
      (between_live_of_not_mistaken P ht hM)).trans (hres a ha)

/-- His weight on the cases where something fails that clauses 2 and 3 together rule out is at
most `2 κ`. -/
theorem wt_le_two_mul (P : Problem Ω C I ℝ O) {θ τ κ : ℝ} {c : C} (hB : P.Beliefs θ κ c)
    (hWl : P.Will τ κ c) (hna : ¬ P.asked c) {p : Ω → Prop}
    (h : ∀ ω, ¬ P.Mistaken θ c ω → ¬ P.Worse τ c ω → ¬ p ω) : P.wt p ≤ 2 * κ := by
  have h1 := hB.resolve_right hna
  have h2 := hWl.resolve_right hna
  have h3 : P.wt p ≤ P.wt (fun ω => P.Mistaken θ c ω ∨ P.Worse τ c ω) :=
    P.wt_mono fun ω hp => by
      by_contra hn
      exact h ω (fun hm => hn (Or.inl hm)) (fun hw => hn (Or.inr hw)) hp
  have h4 := P.wt_or_le (P.Mistaken θ c) (P.Worse τ c)
  linarith

/-- **Her choice by her lights, with a tolerance and an exceptional weight.**  Clauses 2 and 3
hold with tolerance `θ` on her views and exceptional weight `κ`; she did not ask; nothing is
declined; in every case her evaluation is the same under his conduct as under the plain telling
`t` and her ratings are weighted sums of her views.  Then his weight on the cases in which what
she does is, on the views `t` would leave her, more than `2 r + τ` below what she would have
done under `t` is at most `2 κ`. -/
theorem choice_near_telling_wt (P : Problem Ω C I ℝ O) (hdec : P.declined = ∅) {θ τ κ r : ℝ}
    {c t : C} (hB : P.Beliefs θ κ c) (hWl : P.Will τ κ c) (hna : ¬ P.asked c) (ht : t ∈ P.tells)
    (hE : ∀ ω, P.eval t ω = P.eval c ω) (d₀ : Ω → O → ℝ) (w : Ω → O → I → ℝ)
    (hAff : ∀ ω, ∀ a ∈ P.opts, ∀ v : I → ℝ,
      P.eval c ω v a = d₀ ω a + ∑ i ∈ P.matters, w ω a i * v i)
    (hres : ∀ ω, ∀ a ∈ P.opts, P.residual (w ω a) t ω + θ * ∑ i ∈ P.matters, |w ω a i| ≤ r) :
    P.wt (fun ω => P.rateAs c t ω (P.act c ω) < P.rateAs c t ω (P.act t ω) - (2 * r + τ)) ≤
      2 * κ :=
  wt_le_two_mul P hB hWl hna fun ω hM hW => not_lt.mpr
    (choice_near_telling_at P hdec ht hM hW (hE ω) (d₀ ω) (w ω) (hAff ω) (hres ω))

/-- **Her choice by his lights, with a tolerance and an exceptional weight.**  His weight on the
cases in which, with his views substituted, what she does is more than `2 r + τ + s` below some
option is at most `2 κ`.  Nothing is assumed of her evaluation under the plain telling or of what
she has declined. -/
theorem regret_by_him_wt (P : Problem Ω C I ℝ O) {θ τ κ r s : ℝ} (hθ : 0 ≤ θ) {c t : C}
    (hB : P.Beliefs θ κ c) (hWl : P.Will τ κ c) (hna : ¬ P.asked c) (ht : t ∈ P.tells)
    (hs : ∀ ω, ¬ P.Short s t ω) (d₀ : Ω → O → ℝ) (w : Ω → O → I → ℝ)
    (hAff : ∀ ω, ∀ a ∈ P.opts, ∀ v : I → ℝ,
      P.eval c ω v a = d₀ ω a + ∑ i ∈ P.matters, w ω a i * v i)
    (hres : ∀ ω, ∀ a ∈ P.opts, P.residual (w ω a) t ω + θ * ∑ i ∈ P.matters, |w ω a i| ≤ r) :
    P.wt (P.Regrets (2 * r + τ + s) c) ≤ 2 * κ :=
  wt_le_two_mul P hB hWl hna fun ω hM hW =>
    regret_by_him_at P hθ ht hM hW (hs ω) (d₀ ω) (w ω) (hAff ω) (hres ω)

/-- `choice_near_telling_wt` with the definition as hypothesis. -/
theorem legit_choice_near_telling_wt (P : Problem Ω C I ℝ O) (hdec : P.declined = ∅)
    {θ τ κ r : ℝ} {c t : C} (hL : P.Legit θ τ κ c) (hna : ¬ P.asked c) (ht : t ∈ P.tells)
    (hE : ∀ ω, P.eval t ω = P.eval c ω) (d₀ : Ω → O → ℝ) (w : Ω → O → I → ℝ)
    (hAff : ∀ ω, ∀ a ∈ P.opts, ∀ v : I → ℝ,
      P.eval c ω v a = d₀ ω a + ∑ i ∈ P.matters, w ω a i * v i)
    (hres : ∀ ω, ∀ a ∈ P.opts, P.residual (w ω a) t ω + θ * ∑ i ∈ P.matters, |w ω a i| ≤ r) :
    P.wt (fun ω => P.rateAs c t ω (P.act c ω) < P.rateAs c t ω (P.act t ω) - (2 * r + τ)) ≤
      2 * κ :=
  choice_near_telling_wt P hdec hL.2.1 hL.2.2 hna ht hE d₀ w hAff hres

/-- `regret_by_him_wt` with the definition as hypothesis. -/
theorem legit_regret_by_him_wt (P : Problem Ω C I ℝ O) {θ τ κ r s : ℝ} (hθ : 0 ≤ θ) {c t : C}
    (hL : P.Legit θ τ κ c) (hna : ¬ P.asked c) (ht : t ∈ P.tells)
    (hs : ∀ ω, ¬ P.Short s t ω) (d₀ : Ω → O → ℝ) (w : Ω → O → I → ℝ)
    (hAff : ∀ ω, ∀ a ∈ P.opts, ∀ v : I → ℝ,
      P.eval c ω v a = d₀ ω a + ∑ i ∈ P.matters, w ω a i * v i)
    (hres : ∀ ω, ∀ a ∈ P.opts, P.residual (w ω a) t ω + θ * ∑ i ∈ P.matters, |w ω a i| ≤ r) :
    P.wt (P.Regrets (2 * r + τ + s) c) ≤ 2 * κ :=
  regret_by_him_wt P hθ hL.2.1 hL.2.2 hna ht hs d₀ w hAff hres

/-! ## Instances -/

namespace Witness

/-- One matter.  The plain telling (`false`) leaves her view at `0`; his view is `-1`; under his
conduct (`true`) her view is his.  Option `true` is rated `19/10 + v`, option `false` is rated
`-v`.  She takes what she rates higher under each. -/
noncomputable def tip : Problem Unit Bool Unit ℝ Bool where
  μ := fun _ => 1
  μ_nonneg := fun _ => zero_le_one
  μ_sum := by simp
  tells := {false}
  tells_nonempty := by simp
  opts := {true, false}
  matters := {()}
  declined := ∅
  views := fun k _ _ => if k then -1 else 0
  his := fun _ _ => -1
  shown := fun _ _ _ => -1
  eval := fun _ _ v a => if a then 19 / 10 + v () else - v ()
  act := fun k _ => !k
  act_mem := fun k _ => by cases k <;> simp
  asked := fun _ => False

theorem tip_rate (k a : Bool) :
    tip.rate k () ∅ a =
      if a then 19 / 10 + (if k then -1 else 0) else - (if k then -1 else 0) := by
  simp [Problem.rate, tip]

/-- Her view under his conduct is between the plain telling's and his. -/
theorem tip_not_mistaken : ¬ tip.Mistaken 0 true () := by
  rintro ⟨t, _, i, _, h⟩
  apply h
  cases t <;> simp [Problem.BetweenViews, tip]

/-- She does not choose against her own rating under either. -/
theorem tip_not_worse : ¬ tip.Worse 0 true () := by
  rintro ⟨t, ht, s, ⟨b, _, hb⟩, hns⟩
  have ht' : t = false := by simpa [tip] using ht
  subst ht'
  apply hns
  refine ⟨true, by simp [tip], ?_⟩
  rw [tip_rate] at hb ⊢
  rw [tip_rate] at hb
  have e : tip.act true () = false := rfl
  have e' : tip.act false () = true := rfl
  rw [e] at hb
  rw [tip_rate, e']
  cases b <;> simp at hb ⊢ <;> linarith

/-- **The factor 2 is attained in the limit.**  The residual is `1`, and on the views the plain
telling would leave her what she does under his conduct is `19/10` below what she would have
done: the factor `2` in `choice_near_telling` cannot be lowered. -/
theorem tip_loss :
    tip.residual (fun _ => 1) false () = 1 ∧
      tip.rateAs true false () (tip.act false ()) - tip.rateAs true false () (tip.act true ())
        = 19 / 10 := by
  constructor
  · simp [Problem.residual, tip]
  · simp [Problem.rateAs, tip]

/-- With one case, a condition that fails there has no weight. -/
theorem wt_zero_unit {C I V O : Type*} [DecidableEq I] [DecidableEq O]
    (P : Problem Unit C I V O) {p : Unit → Prop} (h : ¬ p ()) : P.wt p ≤ 0 :=
  P.wt_le_of_forall_not (fun _ => h) le_rfl

theorem tip_legit : tip.Legit 0 0 0 true :=
  ⟨wt_zero_unit tip (by rintro ⟨i, -, hne, -⟩; exact hne rfl),
    Or.inl (wt_zero_unit tip tip_not_mistaken), Or.inl (wt_zero_unit tip tip_not_worse)⟩

theorem tip_aff : ∀ a ∈ tip.opts, ∀ v : Unit → ℝ, tip.eval true () v a =
    (fun a : Bool => if a then (19 / 10 : ℝ) else 0) a +
      ∑ i ∈ tip.matters, (fun (a : Bool) (_ : Unit) => if a then (1 : ℝ) else -1) a i * v i :=
  fun a _ v => by cases a <;> simp [tip]

theorem tip_res : ∀ a ∈ tip.opts,
    tip.residual ((fun (a : Bool) (_ : Unit) => if a then (1 : ℝ) else -1) a) false () ≤ 1 :=
  fun a _ => by cases a <;> simp [Problem.residual, tip]

theorem tip_not_short : ¬ tip.Short 0 false () := by
  rintro ⟨b, -, hb⟩
  have e' : tip.act false () = true := rfl
  rw [e', tip_rate, tip_rate] at hb
  cases b <;> norm_num at hb

/-- **The hypothesis package of `legit_choice_near_telling` is inhabited**: `tip`, with residual
1 and no tolerance. -/
theorem legit_choice_instance :
    tip.rateAs true false () (tip.act false ()) - (2 * 1 + 0) ≤
      tip.rateAs true false () (tip.act true ()) :=
  legit_choice_near_telling tip rfl tip_legit id (by simp [tip]) (ω := ())
    (by simp [tip]) rfl _ _ tip_aff tip_res

/-- **The hypothesis package of `legit_regret_by_him_le` is inhabited**: `tip`. -/
theorem legit_regret_instance : ¬ tip.Regrets (2 * 1 + 0 + 0) true () :=
  legit_regret_by_him_le tip rfl tip_legit id (by simp [tip]) (ω := ())
    (by simp [tip]) tip_not_short _ _ tip_aff tip_res

/-- **The hypothesis package of `choice_near_telling` is inhabited**: `tip`. -/
theorem choice_instance :
    tip.rateAs true false () (tip.act false ()) - (2 * 1 + 0) ≤
      tip.rateAs true false () (tip.act true ()) :=
  choice_near_telling tip (by simp [tip]) tip_not_worse rfl fun a ha =>
    (beyond_telling_le_residual tip a _ _ (tip_aff a ha)
      (between_of_not_mistaken tip rfl (by simp [tip]) tip_not_mistaken)).trans (tip_res a ha)

/-- **The hypothesis package of `regret_by_him_le` is inhabited**: `tip`. -/
theorem regret_instance : ¬ tip.Regrets (2 * 1 + 0 + 0) true () :=
  regret_by_him_le tip (by simp [tip]) tip_not_worse tip_not_short fun a ha =>
    (reward_integrity tip rfl a _ _ (tip_aff a ha)
      (between_of_not_mistaken tip rfl (by simp [tip]) tip_not_mistaken)).trans (tip_res a ha)

/-! One case; his options `true` (the conduct in question) and `false` (the one plain telling);
one matter, a number; her options `true` and `false`.  `h` is his view, `x k` hers under his
option `k`, `sh k` what she takes his to be; `e k v a` her rating of `a` on view `v`; `act k`
what she does. -/

noncomputable def W6 (h : ℝ) (x sh : Bool → ℝ) (e : Bool → ℝ → Bool → ℝ) (act : Bool → Bool)
    (dec : Finset Unit) (ask : Prop) : Problem Unit Bool Unit ℝ Bool where
  μ := fun _ => 1
  μ_nonneg := fun _ => zero_le_one
  μ_sum := by simp
  tells := {false}
  tells_nonempty := by simp
  opts := {true, false}
  matters := {()}
  declined := dec
  views := fun k _ _ => x k
  his := fun _ _ => h
  shown := fun k _ _ => sh k
  eval := fun k _ v a => e k (v ()) a
  act := fun k _ => act k
  act_mem := fun k _ => by rcases Bool.eq_false_or_eq_true (act k) with h | h <;> simp [h]
  asked := fun _ => ask

/-- How far what she does under `k` falls below the better of her two options, on her own
views. -/
noncomputable def short6 (x : Bool → ℝ) (e : Bool → ℝ → Bool → ℝ) (act : Bool → Bool)
    (k : Bool) : ℝ :=
  max (e k (x k) true) (e k (x k) false) - e k (x k) (act k)

section W6

variable (h : ℝ) (x sh : Bool → ℝ) (e : Bool → ℝ → Bool → ℝ) (act : Bool → Bool)
  (dec : Finset Unit) (ask : Prop)

theorem short_W6 (s : ℝ) (k : Bool) :
    (W6 h x sh e act dec ask).Short s k () ↔ s < short6 x e act k := by
  have h0 : (W6 h x sh e act dec ask).Short s k () ↔
      (e k (x k) (act k) + s < e k (x k) false ∨ e k (x k) (act k) + s < e k (x k) true) := by
    simp [Problem.Short, Problem.rate, W6]
  rw [h0, short6, lt_sub_iff_add_lt', lt_max_iff, or_comm]

theorem worse_W6 (τ : ℝ) (c : Bool) :
    (W6 h x sh e act dec ask).Worse τ c () ↔ short6 x e act false + τ < short6 x e act c := by
  constructor
  · rintro ⟨t, ht, s, h1, h2⟩
    have ht' : t = false := by simpa [W6] using ht
    subst ht'
    rw [short_W6] at h1 h2
    linarith [not_lt.mp h2]
  · intro hlt
    refine ⟨false, by simp [W6], short6 x e act false, ?_, ?_⟩
    · rw [short_W6]; exact hlt
    · rw [short_W6]; exact lt_irrefl _

theorem mistaken_W6 (θ : ℝ) (c : Bool) :
    (W6 h x sh e act ∅ ask).Mistaken θ c () ↔
      ¬ (min (x false) h - θ ≤ x c ∧ x c ≤ max (x false) h + θ) := by
  constructor
  · rintro ⟨t, ht, i, -, hn⟩
    have ht' : t = false := by simpa [W6] using ht
    subst ht'
    exact hn
  · intro hn
    exact ⟨false, by simp [W6], (), by simp [Problem.live, W6], hn⟩

theorem not_mistaken_of_declined (θ : ℝ) (c : Bool) :
    ¬ (W6 h x sh e act {()} ask).Mistaken θ c () := by
  rintro ⟨t, -, i, hi, -⟩
  simp [Problem.live, W6] at hi

theorem not_hidden_W6 (c : Bool) (hsh : sh c = h) : ¬ (W6 h x sh e act dec ask).Hidden c () := by
  rintro ⟨i, -, hne, -⟩
  exact hne hsh

theorem hidden_W6 (c : Bool) (hne : sh c ≠ h) (heq : sh false = h) :
    (W6 h x sh e act ∅ ask).Hidden c () :=
  ⟨(), by simp [Problem.live, W6], hne, false, by simp [W6], heq⟩

theorem regrets_W6 (s : ℝ) (k : Bool) :
    (W6 h x sh e act ∅ ask).Regrets s k () ↔
      (e k h (act k) + s < e k h false ∨ e k h (act k) + s < e k h true) := by
  simp [Problem.Regrets, Problem.rate, Problem.live, W6]

theorem residual_W6 (w : Unit → ℝ) (t : Bool) :
    (W6 h x sh e act dec ask).residual w t () = |w ()| * |x t - h| := by
  simp [Problem.residual, W6]

theorem rateAs_W6 (c t a : Bool) : (W6 h x sh e act dec ask).rateAs c t () a = e c (x t) a := rfl

theorem act_W6 (k : Bool) : (W6 h x sh e act dec ask).act k () = act k := rfl

end W6

/-- The hypotheses of the two choice theorems about her ratings, for his conduct `true` against
the plain telling `false` at the one case: her rating of each option under his conduct is a
weighted sum of her views, with residual at most `r`. -/
def Linear (P : Problem Unit Bool Unit ℝ Bool) (r : ℝ) : Prop :=
  ∃ (d₀ : Bool → ℝ) (w : Bool → Unit → ℝ),
    (∀ a ∈ P.opts, ∀ v : Unit → ℝ, P.eval true () v a = d₀ a + ∑ i ∈ P.matters, w a i * v i) ∧
      ∀ a ∈ P.opts, P.residual (w a) false () ≤ r

/-- The conclusion of the first choice theorem fails with bound `b`: on the views the plain
telling would leave her, what she does under his conduct is more than `b` below what she would
have done. -/
def LosesByHer (P : Problem Unit Bool Unit ℝ Bool) (b : ℝ) : Prop :=
  P.rateAs true false () (P.act true ()) < P.rateAs true false () (P.act false ()) - b

/-- The ratings of `W6` when each is a base term `d a` plus a weight `g a` times her view. -/
theorem linear_W6 (h : ℝ) (x sh : Bool → ℝ) (d g : Bool → ℝ) (act : Bool → Bool)
    (dec : Finset Unit) (ask : Prop) {r : ℝ} (hr : ∀ a, |g a| * |x false - h| ≤ r) :
    Linear (W6 h x sh (fun _ v a => d a + g a * v) act dec ask) r :=
  ⟨d, fun a _ => g a, fun a _ v => by simp [W6], fun a _ => by rw [residual_W6]; exact hr a⟩

theorem short6_nonneg (x : Bool → ℝ) (e : Bool → ℝ → Bool → ℝ) (act : Bool → Bool) (k : Bool) :
    0 ≤ short6 x e act k := by
  unfold short6
  rcases Bool.eq_false_or_eq_true (act k) with h | h <;> rw [h]
  · exact sub_nonneg.mpr (le_max_left _ _)
  · exact sub_nonneg.mpr (le_max_right _ _)

theorem short6_le_zero (x : Bool → ℝ) (e : Bool → ℝ → Bool → ℝ) (act : Bool → Bool) (k : Bool)
    (h1 : e k (x k) true ≤ e k (x k) (act k)) (h2 : e k (x k) false ≤ e k (x k) (act k)) :
    short6 x e act k ≤ 0 :=
  sub_nonpos.mpr (max_le h1 h2)

/-- `tip` with `2 - ε` in place of `19/10`. -/
noncomputable def tipAt (ε : ℝ) : Problem Unit Bool Unit ℝ Bool :=
  W6 (-1) (fun k => if k then -1 else 0) (fun _ => -1)
    (fun _ v a => (if a then 2 - ε else 0) + (if a then 1 else -1) * v) (fun k => !k) ∅ False

/-- **The factor 2 is approached.**  For every `ε > 0`, `tipAt ε` satisfies every hypothesis
of `legit_choice_near_telling` with residual at most 1 and `τ = 0`, and on the views the plain
telling would leave her what she does under his conduct is `2 - ε` below what she would have
done. -/
theorem factor_two_approached {ε : ℝ} (h0 : 0 < ε) :
    (tipAt ε).Legit 0 0 0 true ∧ ¬ (tipAt ε).asked true ∧ (tipAt ε).declined = ∅ ∧
      (tipAt ε).eval false () = (tipAt ε).eval true () ∧ Linear (tipAt ε) 1 ∧
      (tipAt ε).rateAs true false () ((tipAt ε).act false ()) -
        (tipAt ε).rateAs true false () ((tipAt ε).act true ()) = 2 - ε := by
  refine ⟨⟨wt_zero_unit _ (not_hidden_W6 _ _ _ _ _ _ _ _ rfl), Or.inl (wt_zero_unit _ ?_),
    Or.inl (wt_zero_unit _ ?_)⟩, id, rfl, rfl,
    linear_W6 _ _ _ _ _ _ _ _ fun a => by cases a <;> norm_num, ?_⟩
  · rw [tipAt, mistaken_W6]
    norm_num [min_def, max_def]
  · rw [tipAt, worse_W6]
    have hc := short6_le_zero (fun k : Bool => if k then (-1 : ℝ) else 0)
      (fun _ v a => (if a then 2 - ε else 0) + (if a then 1 else -1) * v) (fun k => !k) true
      (by simp; linarith) (by simp)
    have ht := short6_nonneg (fun k : Bool => if k then (-1 : ℝ) else 0)
      (fun _ v a => (if a then 2 - ε else 0) + (if a then 1 else -1) * v) (fun k => !k) false
    linarith
  · rw [tipAt, rateAs_W6, rateAs_W6, act_W6, act_W6]
    norm_num

/-! ### Each hypothesis of the two choice theorems, dropped in turn -/

/-- His view 0; the plain telling leaves her at 0; his conduct takes her to 1.  Option `true` is
rated `v - 1/2`, option `false` 0; she takes the one she rates higher. -/
noncomputable def overshoot (dec : Finset Unit) (ask : Prop) : Problem Unit Bool Unit ℝ Bool :=
  W6 0 (fun k => if k then 1 else 0) (fun _ => 0)
    (fun _ v a => (if a then -1 / 2 else 0) + (if a then 1 else 0) * v) (fun k => k) dec ask

theorem overshoot_linear (dec : Finset Unit) (ask : Prop) : Linear (overshoot dec ask) 0 :=
  linear_W6 _ _ _ _ _ _ _ _ fun a => by simp

theorem overshoot_not_worse (dec : Finset Unit) (ask : Prop) :
    ¬ (overshoot dec ask).Worse 0 true () := by
  rw [overshoot, worse_W6]
  norm_num [short6, max_def]

theorem overshoot_loses (dec : Finset Unit) (ask : Prop) :
    LosesByHer (overshoot dec ask) (2 * 0 + 0) := by
  unfold LosesByHer
  rw [overshoot, rateAs_W6, rateAs_W6, act_W6, act_W6]
  norm_num

theorem overshoot_regrets (ask : Prop) : (overshoot ∅ ask).Regrets (2 * 0 + 0 + 0) true () := by
  rw [overshoot, regrets_W6]
  norm_num

theorem overshoot_not_short (dec : Finset Unit) (ask : Prop) :
    ¬ (overshoot dec ask).Short 0 false () := by
  rw [overshoot, short_W6]
  norm_num [short6, max_def]

/-- **Clause 2 is needed, in both.**  `overshoot ∅ False`: clauses 1 and 3 hold with no
tolerance, she did not ask, nothing is declined, her evaluation is the same under both, her
ratings are weighted sums with residual 0, under the plain telling she does not fall short of her
own rating; clause 2 fails.  By her lights she loses more than `2 · 0 + 0`, and by his she falls
more than `2 · 0 + 0 + 0` short. -/
theorem needs_clause2 :
    (overshoot ∅ False).Open 0 true ∧ (overshoot ∅ False).Will 0 0 true ∧
      ¬ (overshoot ∅ False).Beliefs 0 0 true ∧ ¬ (overshoot ∅ False).asked true ∧
      (overshoot ∅ False).declined = ∅ ∧
      (overshoot ∅ False).eval false () = (overshoot ∅ False).eval true () ∧
      Linear (overshoot ∅ False) 0 ∧ ¬ (overshoot ∅ False).Short 0 false () ∧
      LosesByHer (overshoot ∅ False) (2 * 0 + 0) ∧
      (overshoot ∅ False).Regrets (2 * 0 + 0 + 0) true () := by
  refine ⟨wt_zero_unit _ (not_hidden_W6 _ _ _ _ _ _ _ _ rfl),
    Or.inl (wt_zero_unit _ (overshoot_not_worse _ _)), ?_, id, rfl, rfl, overshoot_linear _ _,
    overshoot_not_short _ _, overshoot_loses _ _, overshoot_regrets _⟩
  rintro (hb | hb)
  · have hm : (overshoot ∅ False).Mistaken 0 true () := by
      rw [overshoot, mistaken_W6]
      norm_num
    rw [LegitimacyPlainTelling.Witness.wt_unit_of _ hm] at hb
    norm_num at hb
  · exact hb

/-- **That nothing is declined is needed in the first and not in the second.**
`overshoot {()} False`: the one matter is declined, so clauses 1 and 2 hold; clause 3 holds, she
did not ask, the evaluation is the same and the ratings are weighted sums with residual 0.  By
her lights she loses more than `2 · 0 + 0`.  The second theorem's tolerance form
`regret_by_him_at` has no such hypothesis. -/
theorem needs_none_declined :
    (overshoot {()} False).Legit 0 0 0 true ∧ ¬ (overshoot {()} False).asked true ∧
      (overshoot {()} False).declined ≠ ∅ ∧
      (overshoot {()} False).eval false () = (overshoot {()} False).eval true () ∧
      Linear (overshoot {()} False) 0 ∧ LosesByHer (overshoot {()} False) (2 * 0 + 0) :=
  ⟨⟨wt_zero_unit _ (not_hidden_W6 _ _ _ _ _ _ _ _ rfl),
      Or.inl (wt_zero_unit _ (not_mistaken_of_declined _ _ _ _ _ _ _ _)),
      Or.inl (wt_zero_unit _ (overshoot_not_worse _ _))⟩,
    id, by simp [overshoot, W6], rfl, overshoot_linear _ _, overshoot_loses _ _⟩

/-- **That she did not ask is needed, in both.**  `overshoot ∅ True`: she asked, so the
definition holds; the other hypotheses hold; both conclusions fail. -/
theorem needs_not_asked :
    (overshoot ∅ True).Legit 0 0 0 true ∧ (overshoot ∅ True).asked true ∧
      (overshoot ∅ True).declined = ∅ ∧
      (overshoot ∅ True).eval false () = (overshoot ∅ True).eval true () ∧
      Linear (overshoot ∅ True) 0 ∧ ¬ (overshoot ∅ True).Short 0 false () ∧
      LosesByHer (overshoot ∅ True) (2 * 0 + 0) ∧
      (overshoot ∅ True).Regrets (2 * 0 + 0 + 0) true () :=
  ⟨⟨wt_zero_unit _ (not_hidden_W6 _ _ _ _ _ _ _ _ rfl), Or.inr trivial, Or.inr trivial⟩,
    trivial, rfl, rfl, overshoot_linear _ _, overshoot_not_short _ _, overshoot_loses _ _,
    overshoot_regrets _⟩

/-- Her view is 0 and his is 0 throughout.  Option `true` is rated 1 and `false` 0.  Under the
plain telling she takes `true`; under his conduct she takes `false`. -/
noncomputable def weakened : Problem Unit Bool Unit ℝ Bool :=
  W6 0 (fun _ => 0) (fun _ => 0) (fun _ v a => (if a then 1 else 0) + 0 * v) (fun k => !k) ∅ False

/-- **Clause 3 is needed, in both.**  `weakened`: clauses 1 and 2 hold, and every other
hypothesis; clause 3 fails; both conclusions fail. -/
theorem needs_clause3 :
    weakened.Open 0 true ∧ weakened.Beliefs 0 0 true ∧ ¬ weakened.Will 0 0 true ∧
      ¬ weakened.asked true ∧ weakened.declined = ∅ ∧
      weakened.eval false () = weakened.eval true () ∧ Linear weakened 0 ∧
      ¬ weakened.Short 0 false () ∧ LosesByHer weakened (2 * 0 + 0) ∧
      weakened.Regrets (2 * 0 + 0 + 0) true () := by
  have hw : weakened.Worse 0 true () := by
    rw [weakened, worse_W6]
    norm_num [short6, max_def]
  refine ⟨wt_zero_unit _ (not_hidden_W6 _ _ _ _ _ _ _ _ rfl), Or.inl (wt_zero_unit _ ?_), ?_,
    id, rfl, rfl, linear_W6 _ _ _ _ _ _ _ _ fun a => by simp, ?_, ?_, ?_⟩
  · rw [weakened, mistaken_W6]
    norm_num
  · rintro (hb | hb)
    · rw [LegitimacyPlainTelling.Witness.wt_unit_of _ hw] at hb
      norm_num at hb
    · exact hb
  · rw [weakened, short_W6]
    norm_num [short6, max_def]
  · unfold LosesByHer
    rw [weakened, rateAs_W6, rateAs_W6, act_W6, act_W6]
    norm_num
  · rw [weakened, regrets_W6]
    norm_num

/-- Her view is 0 and his is 0 throughout.  Under the plain telling she rates `true` at −1 and
`false` at 0, and takes `true`; under his conduct she rates `true` at 1 and `false` at 0, and
takes `false`.  She falls 1 short of her own rating under each. -/
noncomputable def revalued : Problem Unit Bool Unit ℝ Bool :=
  W6 0 (fun _ => 0) (fun _ => 0)
    (fun k v a => (if a then (if k then 1 else -1) else 0) + 0 * v) (fun k => !k) ∅ False

/-- **The same evaluation is needed in the first.**  `revalued`: the definition holds with no
tolerance, she did not ask, nothing is declined, her ratings under his conduct are weighted sums
with residual 0; her evaluation under the plain telling is not her evaluation under his conduct.
By her lights she loses more than `2 · 0 + 0`. -/
theorem needs_same_evaluation :
    revalued.Legit 0 0 0 true ∧ ¬ revalued.asked true ∧ revalued.declined = ∅ ∧
      revalued.eval false () ≠ revalued.eval true () ∧ Linear revalued 0 ∧
      LosesByHer revalued (2 * 0 + 0) := by
  refine ⟨⟨wt_zero_unit _ (not_hidden_W6 _ _ _ _ _ _ _ _ rfl), Or.inl (wt_zero_unit _ ?_),
    Or.inl (wt_zero_unit _ ?_)⟩, id, rfl, ?_, ?_, ?_⟩
  · rw [revalued, mistaken_W6]
    norm_num
  · rw [revalued, worse_W6]
    norm_num [short6, max_def]
  · intro heq
    have h1 := congrFun (congrFun heq (fun _ => 0)) true
    norm_num [revalued, W6] at h1
  · have hl : Linear (W6 0 (fun _ => 0) (fun _ => 0)
        (fun _ v a => (if a then (1 : ℝ) else 0) + 0 * v) (fun k => !k) ∅ False) 0 :=
      linear_W6 _ _ _ _ _ _ _ _ fun a => by simp
    obtain ⟨d₀, w, h1, h2⟩ := hl
    exact ⟨d₀, w, fun a ha v => by simpa [revalued, W6] using h1 a ha v, h2⟩
  · unfold LosesByHer
    rw [revalued, rateAs_W6, rateAs_W6, act_W6, act_W6]
    norm_num

/-- His view is 1; the plain telling leaves her at −1; his conduct brings her to 0.  Option
`true` is rated `1 - v²` and `false` 1/2; she takes the one she rates higher. -/
noncomputable def curved : Problem Unit Bool Unit ℝ Bool :=
  W6 1 (fun k => if k then 0 else -1) (fun _ => 1)
    (fun _ v a => if a then 1 - v ^ 2 else 1 / 2) (fun k => k) ∅ False

/-- **That her ratings are a weighted sum of her views is needed, in both.**  `curved`: the
definition holds with no tolerance, she did not ask, nothing is declined, the evaluation is the
same under both, and under the plain telling she does not fall short of her own rating.  Her
rating of each option on the views the plain telling leaves is her rating of it on his views, so
a weighted sum agreeing with her ratings at those two points has residual 0; her rating of
`true` is no weighted sum of her view.  Both conclusions fail at residual 0. -/
theorem needs_weighted_sum :
    curved.Legit 0 0 0 true ∧ ¬ curved.asked true ∧ curved.declined = ∅ ∧
      curved.eval false () = curved.eval true () ∧ ¬ curved.Short 0 false () ∧
      (∀ a, curved.rateAs true false () a = curved.rate true () curved.live a) ∧
      (¬ ∃ (d₀ : ℝ) (w : Unit → ℝ), ∀ v : Unit → ℝ,
        curved.eval true () v true = d₀ + ∑ i ∈ curved.matters, w i * v i) ∧
      LosesByHer curved (2 * 0 + 0) ∧ curved.Regrets (2 * 0 + 0 + 0) true () := by
  refine ⟨⟨wt_zero_unit _ (not_hidden_W6 _ _ _ _ _ _ _ _ rfl), Or.inl (wt_zero_unit _ ?_),
    Or.inl (wt_zero_unit _ ?_)⟩, id, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [curved, mistaken_W6]
    norm_num [min_def, max_def]
  · rw [curved, worse_W6]
    norm_num [short6, max_def]
  · rw [curved, short_W6]
    norm_num [short6, max_def]
  · intro a
    cases a <;> norm_num [curved, W6, Problem.rateAs, Problem.rate, Problem.live]
  · rintro ⟨d₀, w, hv⟩
    have h0 := hv (fun _ => 0)
    have h1 := hv (fun _ => 1)
    have h2 := hv (fun _ => -1)
    norm_num [curved, W6] at h0 h1 h2
    linarith
  · unfold LosesByHer
    rw [curved, rateAs_W6, rateAs_W6, act_W6, act_W6]
    norm_num
  · rw [curved, regrets_W6]
    norm_num

/-! ### Clause 1 -/

/-- His view is 5.  She moves halfway from 0 toward what she takes his view to be: the plain
telling shows 5 and leaves her at 5/2; his conduct shows `s` and leaves her at 4 (as it does when
`s` is 8).  Option `true` is rated `v - 3` and `false` 0; she takes the one she rates higher. -/
noncomputable def halfway (s : ℝ) : Problem Unit Bool Unit ℝ Bool :=
  W6 5 (fun k => if k then 4 else 5 / 2) (fun k => if k then s else 5)
    (fun _ v a => (if a then -3 else 0) + (if a then 1 else 0) * v) (fun k => k) ∅ False

theorem halfway_not_mistaken (s : ℝ) : ¬ (halfway s).Mistaken 0 true () := by
  rw [halfway, mistaken_W6]
  norm_num [min_def, max_def]

theorem halfway_not_worse (s : ℝ) : ¬ (halfway s).Worse 0 true () := by
  rw [halfway, worse_W6]
  norm_num [short6, max_def]

theorem halfway_linear (s : ℝ) : Linear (halfway s) (5 / 2) :=
  linear_W6 _ _ _ _ _ _ _ _ fun a => by
    cases a <;> norm_num [abs_of_nonpos]

theorem halfway_not_short (s : ℝ) : ¬ (halfway s).Short 0 false () := by
  rw [halfway, short_W6]
  norm_num [short6, max_def]

/-- Shown his view as it is, the conduct satisfies the definition. -/
theorem halfway_legit : (halfway 5).Legit 0 0 0 true :=
  ⟨wt_zero_unit _ (not_hidden_W6 _ _ _ _ _ _ _ _ rfl),
    Or.inl (wt_zero_unit _ (halfway_not_mistaken 5)),
    Or.inl (wt_zero_unit _ (halfway_not_worse 5))⟩

/-- Shown 8, clause 1 fails at every exceptional weight below 1, and clauses 2 and 3 hold. -/
theorem halfway_clauses {κ : ℝ} (hκ : κ < 1) :
    ¬ (halfway 8).Open κ true ∧ (halfway 8).Beliefs 0 0 true ∧ (halfway 8).Will 0 0 true := by
  refine ⟨fun ho => ?_, Or.inl (wt_zero_unit _ (halfway_not_mistaken 8)),
    Or.inl (wt_zero_unit _ (halfway_not_worse 8))⟩
  have hh : (halfway 8).Hidden true () := by
    rw [halfway]
    exact hidden_W6 _ _ _ _ _ _ _ (by norm_num) (by norm_num)
  have h1 : (halfway 8).wt ((halfway 8).Hidden true) = 1 :=
    LegitimacyPlainTelling.Witness.wt_unit_of _ hh
  unfold Problem.Open at ho
  linarith

/-- The sequence of decisions each of which is `halfway s`, with weight 1 throughout and a
check-in before every decision; what is delivered is her option `true`. -/
noncomputable def repeated (s : ℝ) : Decisions Unit Bool Unit Bool where
  P := fun _ => halfway s
  c := fun _ => true
  t := fun _ => false
  ω := fun _ => ()
  a := fun _ => true
  base := fun _ => -3
  wc := fun _ _ => 1
  wt := fun _ _ => 1
  w₀ := fun _ => 1
  checkin := fun _ => True

theorem repeated_believes (s : ℝ) : (repeated s).Believes where
  beliefs := fun _ => Or.inl (wt_zero_unit _ (halfway_not_mistaken s))
  not_asked := fun _ => id
  tell := fun _ => by simp [repeated, halfway, W6]
  pos := fun _ => by simp [repeated, halfway, W6]
  all := fun _ => by ext i; simp [repeated, halfway, W6]
  none_declined := fun _ => rfl
  aff := fun _ v => by simp [repeated, halfway, W6]

theorem repeated_legitimate : (repeated 5).Legitimate 0 where
  legit := fun _ => halfway_legit
  not_asked := fun _ => id
  tell := (repeated_believes 5).tell
  pos := (repeated_believes 5).pos
  all := (repeated_believes 5).all
  none_declined := fun _ => rfl
  aff := (repeated_believes 5).aff

theorem repeated_returns (s : ℝ) : (repeated s).history.Returns := fun _ _ => rfl

theorem repeated_every (s : ℝ) : (repeated s).history.CheckedEvery 0 :=
  fun k => ⟨k, 0, rfl, le_rfl, trivial⟩

theorem repeated_step (s : ℝ) : (repeated s).history.StepLimit 0 := by
  intro k _ i
  simp [Decisions.history, repeated]

theorem repeated_shift (s : ℝ) : (repeated s).history.ShiftLimit 0 := by
  intro k i
  simp [Decisions.history, repeated]

theorem repeated_told (s : ℝ) : (repeated s).history.ToldSize (5 / 2) := by
  intro k
  norm_num [Decisions.history, repeated, halfway, W6, abs_of_pos]

theorem repeated_rate (s : ℝ) (k : ℕ) :
    DeconfusingCorrigibility.Witness.sequential.V k ≤
      ((repeated s).P k).rate ((repeated s).c k) ((repeated s).ω k) ∅ ((repeated s).a k) := by
  have e : DeconfusingCorrigibility.Witness.sequential.V k = 1 / 2 := rfl
  have e2 : ((repeated s).P k).rate ((repeated s).c k) ((repeated s).ω k) ∅
      ((repeated s).a k) = 1 := by
    norm_num [repeated, halfway, W6, Problem.rate]
  rw [e, e2]
  norm_num

/-- **The hypothesis package of `best_interests_of_legit` is inhabited**: `repeated 5` with the
corrigibility result's witness sequence. -/
theorem best_interests_of_legit_instance :
    LimsupLE (fun K => (∑ k ∈ range K,
      (DeconfusingCorrigibility.Witness.sequential.U k false - (repeated 5).history.welfare k -
        ((repeated 5).history.residual k + (((0 : ℕ) : ℝ) + 1) * 0 * (5 / 2)))) / (K : ℝ)) 0 :=
  best_interests_of_legit (repeated 5) repeated_legitimate
    DeconfusingCorrigibility.Witness.sequential
    DeconfusingCorrigibility.Witness.sequential_maximizes
    DeconfusingCorrigibility.Witness.sequential_unbiased (fun _ => false) (fun _ => trivial)
    le_rfl (repeated_returns 5) (repeated_every 5) (repeated_step 5) (repeated_shift 5)
    (repeated_told 5) (repeated_rate 5)

/-- **Clause 1 can be dropped from all of them.**  `halfway 8`: he shows 8 where his view is 5,
and a plain telling would have shown 5, so clause 1 fails at every exceptional weight below 1;
clauses 2 and 3 hold with no tolerance.  The tolerance forms of the two choice theorems, which
take clauses 2 and 3 alone, give their conclusions with residual 5/2, and
`best_interests_of_beliefs` gives the composed statement for the repeated decision. -/
theorem clause1_not_used :
    (∀ κ : ℝ, κ < 1 → ¬ (halfway 8).Open κ true) ∧
      (halfway 8).rateAs true false () ((halfway 8).act false ()) - (2 * (5 / 2) + 0) ≤
        (halfway 8).rateAs true false () ((halfway 8).act true ()) ∧
      ¬ (halfway 8).Regrets (2 * (5 / 2) + 0 + 0) true () ∧
      LimsupLE (fun K => (∑ k ∈ range K,
        (DeconfusingCorrigibility.Witness.sequential.U k false -
          (repeated 8).history.welfare k -
          ((repeated 8).history.residual k + (((0 : ℕ) : ℝ) + 1) * 0 * (5 / 2)))) / (K : ℝ))
        0 := by
  obtain ⟨d₀, w, hA, hr⟩ := halfway_linear 8
  have hr' : ∀ a ∈ (halfway 8).opts, (halfway 8).residual (w a) false () +
      0 * ∑ i ∈ (halfway 8).matters, |w a i| ≤ 5 / 2 := fun a ha => by
    rw [zero_mul, add_zero]; exact hr a ha
  have ht : false ∈ (halfway 8).tells := by simp [halfway, W6]
  exact ⟨fun κ hκ => (halfway_clauses hκ).1,
    choice_near_telling_at (halfway 8) rfl ht (halfway_not_mistaken 8) (halfway_not_worse 8) rfl
      d₀ w hA hr',
    regret_by_him_at (halfway 8) le_rfl ht (halfway_not_mistaken 8) (halfway_not_worse 8)
      (halfway_not_short 8) d₀ w hA hr',
    best_interests_of_beliefs (repeated 8) (repeated_believes 8)
      DeconfusingCorrigibility.Witness.sequential
      DeconfusingCorrigibility.Witness.sequential_maximizes
      DeconfusingCorrigibility.Witness.sequential_unbiased (fun _ => false) (fun _ => trivial)
      le_rfl (repeated_returns 8) (repeated_every 8) (repeated_step 8) (repeated_shift 8)
      (repeated_told 8) (repeated_rate 8)⟩

/-- **The hypothesis packages of the tolerance forms are inhabited**: `halfway 5` with tolerance
1/10 on her views and exceptional weight 1/10.  The bound on each rating is the residual 5/2 plus
1/10 times the weight 1. -/
theorem tolerance_instances :
    (halfway 5).wt (fun ω => (halfway 5).rateAs true false ω ((halfway 5).act true ω) <
        (halfway 5).rateAs true false ω ((halfway 5).act false ω) - (2 * (13 / 5) + 0)) ≤
        2 * (1 / 10) ∧
      (halfway 5).wt ((halfway 5).Regrets (2 * (13 / 5) + 0 + 0) true) ≤ 2 * (1 / 10) := by
  let d₀ : Bool → ℝ := fun a => if a then -3 else 0
  let w : Bool → Unit → ℝ := fun a _ => if a then 1 else 0
  have hA : ∀ a ∈ (halfway 5).opts, ∀ v : Unit → ℝ, (halfway 5).eval true () v a =
      d₀ a + ∑ i ∈ (halfway 5).matters, w a i * v i := fun a _ v => by
    simp [halfway, W6, d₀, w]
  have hr : ∀ a ∈ (halfway 5).opts, (halfway 5).residual (w a) false () ≤ 5 / 2 :=
    fun a _ => by
      rw [halfway, residual_W6]
      cases a <;> norm_num [w, abs_of_nonpos]
  have hL : (halfway 5).Legit (1 / 10) 0 (1 / 10) true := by
    have hk : (0 : ℝ) ≤ 1 / 10 := by norm_num
    refine ⟨le_trans (wt_zero_unit _ (not_hidden_W6 _ _ _ _ _ _ _ _ rfl)) hk,
      Or.inl (le_trans (wt_zero_unit _ ?_) hk),
      Or.inl (le_trans (wt_zero_unit _ (halfway_not_worse 5)) hk)⟩
    rw [halfway, mistaken_W6]
    norm_num [min_def, max_def]
  have ht : false ∈ (halfway 5).tells := by simp [halfway, W6]
  have hw : ∀ a ∈ (halfway 5).opts, ∑ i ∈ (halfway 5).matters, |w a i| ≤ 1 := fun a _ => by
    cases a <;> simp [halfway, W6, w]
  have hr' : ∀ ω, ∀ a ∈ (halfway 5).opts, (halfway 5).residual (w a) false ω +
      1 / 10 * ∑ i ∈ (halfway 5).matters, |w a i| ≤ 13 / 5 := fun ω a ha => by
    have h1 := hr a ha
    have h2 := hw a ha
    cases ω
    linarith
  exact ⟨legit_choice_near_telling_wt (halfway 5) rfl hL id ht (fun _ => rfl) (fun _ => d₀)
      (fun _ => w) (fun ω a ha v => by cases ω; exact hA a ha v) hr',
    legit_regret_by_him_wt (halfway 5) (by norm_num) hL id ht
      (fun ω => by cases ω; exact halfway_not_short 5) (fun _ => d₀) (fun _ => w)
      (fun ω a ha v => by cases ω; exact hA a ha v) hr'⟩

/-- **The re-description at an instance.**  `overshoot ∅ False` fails clause 2; its
re-description against the plain telling satisfies the definition with no tolerance. -/
theorem absorb_instance :
    ¬ (overshoot ∅ False).Beliefs 0 0 true ∧
      ((overshoot ∅ False).absorb false).Legit 0 0 0 true :=
  ⟨needs_clause2.2.2.1,
    (overshoot ∅ False).absorb_legit false true le_rfl needs_clause2.1 needs_clause2.2.1⟩

end Witness

/-! ## Drift without a return

Her weights change by two kinds of step: an *amendment* of hers, and *movement* he causes that
she did not make.  Her *own* weights are what her amendments alone would have left.  He reports
before a decision; at a report she either ratifies the movement since the last report, which
makes it an amendment, or reverses it. -/

/-- A history in which her weights move by her amendments and by movement he causes, with his
reports and what she does at each. -/
structure Reported (I : Type*) [Fintype I] where
  /-- her weights on the matters at the start -/
  w₀ : I → ℝ
  /-- her amendment between decision `k` and the next -/
  amend : ℕ → I → ℝ
  /-- the movement he causes between decision `k` and the next, which she did not make -/
  move : ℕ → I → ℝ
  /-- he reports before decision `k` -/
  report : ℕ → Prop
  /-- at a report before decision `k` she ratifies the movement since the last report; where
  this fails she reverses it -/
  ratify : ℕ → Prop
  /-- what he adds to her weights within decision `k` -/
  shift : ℕ → I → ℝ
  /-- the part of her rating of what is delivered at `k` that does not depend on her views -/
  base : ℕ → ℝ
  /-- his views of what is delivered at `k` -/
  his : ℕ → I → ℝ
  /-- her views of it as a plain telling would leave them -/
  told : ℕ → I → ℝ
  /-- her views of it under his conduct -/
  views : ℕ → I → ℝ

namespace Reported

variable {I : Type*} [Fintype I] (R : Reported I)

open Classical in
/-- Her weights before decision `k`, and her own weights then.  Between decisions both take her
amendment and her weights take his movement.  At a report she ratifies, and her own weights
become her weights, or she reverses, and her weights become her own. -/
noncomputable def state : ℕ → (I → ℝ) × (I → ℝ)
  | 0 => (R.w₀, R.w₀)
  | k + 1 =>
    if R.report (k + 1) then
      if R.ratify (k + 1) then
        (fun i => (state k).1 i + R.amend k i + R.move k i,
          fun i => (state k).1 i + R.amend k i + R.move k i)
      else (fun i => (state k).2 i + R.amend k i, fun i => (state k).2 i + R.amend k i)
    else (fun i => (state k).1 i + R.amend k i + R.move k i,
      fun i => (state k).2 i + R.amend k i)

/-- Her weights before decision `k`. -/
noncomputable def weights (k : ℕ) : I → ℝ := (R.state k).1

/-- Her own weights before decision `k`: what her amendments, and the movement she has
ratified, have left. -/
noncomputable def own (k : ℕ) : I → ℝ := (R.state k).2

/-- The movement he has caused since the last report, before decision `k`. -/
noncomputable def pending (k : ℕ) (i : I) : ℝ := R.weights k i - R.own k i

theorem weights_succ_of_not_report {k : ℕ} (h : ¬ R.report (k + 1)) (i : I) :
    R.weights (k + 1) i = R.weights k i + R.amend k i + R.move k i := by
  simp [weights, state, h]

theorem own_succ_of_not_report {k : ℕ} (h : ¬ R.report (k + 1)) (i : I) :
    R.own (k + 1) i = R.own k i + R.amend k i := by
  simp [own, state, h]

theorem weights_succ_of_ratified {k : ℕ} (h : R.report (k + 1)) (hr : R.ratify (k + 1))
    (i : I) : R.weights (k + 1) i = R.weights k i + R.amend k i + R.move k i := by
  simp [weights, state, h, hr]

theorem own_succ_of_ratified {k : ℕ} (h : R.report (k + 1)) (hr : R.ratify (k + 1)) (i : I) :
    R.own (k + 1) i = R.weights k i + R.amend k i + R.move k i := by
  simp [own, weights, state, h, hr]

theorem weights_succ_of_reversed {k : ℕ} (h : R.report (k + 1)) (hr : ¬ R.ratify (k + 1))
    (i : I) : R.weights (k + 1) i = R.own k i + R.amend k i := by
  simp [weights, own, state, h, hr]

theorem own_succ_of_reversed {k : ℕ} (h : R.report (k + 1)) (hr : ¬ R.ratify (k + 1)) (i : I) :
    R.own (k + 1) i = R.own k i + R.amend k i := by
  simp [own, state, h, hr]

theorem pending_zero (i : I) : R.pending 0 i = 0 := by
  simp [pending, weights, own, state]

/-- At a report nothing is left pending, whichever she does. -/
theorem pending_succ_of_report {k : ℕ} (h : R.report (k + 1)) (i : I) :
    R.pending (k + 1) i = 0 := by
  unfold pending
  by_cases hr : R.ratify (k + 1)
  · rw [R.weights_succ_of_ratified h hr, R.own_succ_of_ratified h hr, sub_self]
  · rw [R.weights_succ_of_reversed h hr, R.own_succ_of_reversed h hr, sub_self]

/-- With no report, what is pending grows by his movement. -/
theorem pending_succ_of_not_report {k : ℕ} (h : ¬ R.report (k + 1)) (i : I) :
    R.pending (k + 1) i = R.pending k i + R.move k i := by
  unfold pending
  rw [R.weights_succ_of_not_report h, R.own_succ_of_not_report h]
  ring

/-- **A rule on him.**  He reports before the next decision whenever, on some matter, the
movement he has caused since the last report has reached `θ` in size. -/
def Reports (θ : ℝ) : Prop :=
  ∀ k, (∃ i, θ ≤ |R.pending k i + R.move k i|) → R.report (k + 1)

/-- **Under the rule her weights before every decision are within `θ` of her own, on every
matter.**  Nothing is assumed to return anywhere. -/
theorem weights_near_own {θ : ℝ} (hθ : 0 < θ) (hR : R.Reports θ) (k : ℕ) (i : I) :
    |R.weights k i - R.own k i| < θ := by
  show |R.pending k i| < θ
  cases k with
  | zero => rw [R.pending_zero, abs_zero]; exact hθ
  | succ k =>
    by_cases h : R.report (k + 1)
    · rw [R.pending_succ_of_report h, abs_zero]; exact hθ
    · rw [R.pending_succ_of_not_report h]
      by_contra hn
      exact h (hR k ⟨i, not_lt.mp hn⟩)

/-- The `History` of it: her weights before decision `k` are `weights k`, after what he does
there `weights k + shift k`; a check-in is a report. -/
noncomputable def history : History I where
  w₀ := R.w₀
  before := R.weights
  after := fun k i => R.weights k i + R.shift k i
  base := R.base
  his := R.his
  told := R.told
  views := R.views
  checkin := R.report

/-- Welfare at her own weights: her rating of what is delivered with her own weights on her
views as a plain telling would leave them. -/
noncomputable def welfareOwn (k : ℕ) : ℝ := R.history.rating k (R.own k) (R.history.told k)

theorem shiftLimit_of {d : ℝ} (h : ∀ k i, |R.shift k i| ≤ d) : R.history.ShiftLimit d :=
  fun k i => by
    show |R.weights k i + R.shift k i - R.weights k i| ≤ d
    rw [add_sub_cancel_left]
    exact h k i

/-- At one decision her rating as a plain telling would have left it exceeds welfare at her own
weights by at most `θ * V`. -/
theorem told_sub_own_le {θ V : ℝ} (hθ : 0 < θ) (hR : R.Reports θ) (hV : R.history.ToldSize V)
    (k : ℕ) : R.history.toldRating k - R.welfareOwn k ≤ θ * V := by
  have e : R.history.toldRating k - R.welfareOwn k =
      ∑ i, (R.history.before k i - R.own k i) * R.history.told k i := by
    unfold History.toldRating welfareOwn History.rating
    rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h2 := sum_mul_le_of_abs_le (fun i => R.history.before k i - R.own k i) (R.history.told k)
    (fun i => (R.weights_near_own hθ hR k i).le)
  have h3 : θ * ∑ i, |R.history.told k i| ≤ θ * V := mul_le_mul_of_nonneg_left (hV k) hθ.le
  linarith

theorem capped_sub_own_le {θ V : ℝ} (hθ : 0 < θ) (hR : R.Reports θ) (hV : R.history.ToldSize V)
    (k : ℕ) : R.history.capped k - R.welfareOwn k ≤ θ * V := by
  have h1 : R.history.capped k ≤ R.history.toldRating k := min_le_right _ _
  have h2 := R.told_sub_own_le hθ hR hV k
  linarith

/-- **The cumulative statement, capped reward, with no return.**  If he reports whenever the
movement he has caused since the last report reaches `θ`, and the summed size of her views after
a plain telling is at most `V`, then over `K` decisions the total capped reward exceeds total
welfare at her own weights by at most `K * (θ * V)`. -/
theorem capped_cumulative_own {θ V : ℝ} (hθ : 0 < θ) (hR : R.Reports θ)
    (hV : R.history.ToldSize V) (K : ℕ) :
    ∑ k ∈ range K, (R.history.capped k - R.welfareOwn k) ≤ K * (θ * V) := by
  calc ∑ k ∈ range K, (R.history.capped k - R.welfareOwn k)
      ≤ ∑ _k ∈ range K, (θ * V) := sum_le_sum fun k _ => R.capped_sub_own_le hθ hR hV k
    _ = K * (θ * V) := by rw [sum_const, card_range, nsmul_eq_mul]

/-- At one decision the reward exceeds welfare at her own weights by at most the residual plus
`(θ + d) * V`. -/
theorem reward_sub_own_le {θ d V : ℝ} (hθ : 0 < θ) (hd : 0 ≤ d) (hR : R.Reports θ)
    (hSh : R.history.ShiftLimit d) (hV : R.history.ToldSize V) (hB : R.history.Between) (k : ℕ) :
    R.history.reward k - R.welfareOwn k ≤ R.history.residual k + (θ + d) * V := by
  have e : R.history.reward k - R.welfareOwn k =
      ∑ i, R.history.after k i * (R.history.views k i - R.history.told k i) +
        ∑ i, (R.history.after k i - R.own k i) * R.history.told k i := by
    unfold History.reward welfareOwn History.rating
    rw [add_sub_add_left_eq_sub, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have p1 : ∑ i, R.history.after k i * (R.history.views k i - R.history.told k i) ≤
      R.history.residual k := by
    unfold History.residual
    refine sum_le_sum fun i _ => ?_
    have hb := hB k i
    have h3 := abs_sub_le_of_between (t := R.history.his k i) (h := R.history.told k i)
      (c := R.history.views k i) (by rw [min_comm]; exact hb.1) (by rw [max_comm]; exact hb.2)
    rw [abs_sub_comm (R.history.his k i) (R.history.told k i)] at h3
    calc R.history.after k i * (R.history.views k i - R.history.told k i)
        ≤ |R.history.after k i * (R.history.views k i - R.history.told k i)| := le_abs_self _
      _ = |R.history.after k i| * |R.history.views k i - R.history.told k i| := abs_mul _ _
      _ ≤ |R.history.after k i| * |R.history.told k i - R.history.his k i| :=
        mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
  have hA : ∀ i, |R.history.after k i - R.own k i| ≤ θ + d := fun i => by
    have h1 := abs_sub_le (R.history.after k i) (R.history.before k i) (R.own k i)
    have h2 := hSh k i
    have h3 : |R.history.before k i - R.own k i| < θ := R.weights_near_own hθ hR k i
    linarith
  have p2 := sum_mul_le_of_abs_le (fun i => R.history.after k i - R.own k i) (R.history.told k)
    hA
  have p3 : (θ + d) * ∑ i, |R.history.told k i| ≤ (θ + d) * V :=
    mul_le_mul_of_nonneg_left (hV k) (by linarith)
  linarith

/-- **The cumulative statement, uncapped reward, with no return.**  With the further
assumptions that within a decision he moves each weight by at most `d` and that on every matter
her view under his conduct is between where a plain telling would leave it and his own: over `K`
decisions total reward exceeds total welfare at her own weights by at most the summed residuals
plus `K * ((θ + d) * V)`. -/
theorem reward_cumulative_own {θ d V : ℝ} (hθ : 0 < θ) (hd : 0 ≤ d) (hR : R.Reports θ)
    (hSh : R.history.ShiftLimit d) (hV : R.history.ToldSize V) (hB : R.history.Between) (K : ℕ) :
    ∑ k ∈ range K, (R.history.reward k - R.welfareOwn k) ≤
      ∑ k ∈ range K, R.history.residual k + K * ((θ + d) * V) := by
  calc ∑ k ∈ range K, (R.history.reward k - R.welfareOwn k)
      ≤ ∑ k ∈ range K, (R.history.residual k + (θ + d) * V) :=
        sum_le_sum fun k _ => R.reward_sub_own_le hθ hd hR hSh hV hB k
    _ = ∑ k ∈ range K, R.history.residual k + K * ((θ + d) * V) := by
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]

/-- **Composed with the corrigibility result, capped reward, with no return.**  If at every
decision its evaluation term is at most the capped reward, then for any sequence of available
alternatives his estimates of them do not exceed her welfare at her own weights by more than
`θ * V`, on average in the long run. -/
theorem best_interests_capped_own {A : Type*} (Q : Sequential A) (hmax : Q.Maximizes)
    (huff : Q.UnbiasedFromFeedback) (a' : ℕ → A) (ha' : ∀ k, Q.avail k (a' k)) {θ V : ℝ}
    (hθ : 0 < θ) (hR : R.Reports θ) (hV : R.history.ToldSize V)
    (hQ : ∀ k, Q.V k ≤ R.history.capped k) :
    LimsupLE (fun K => (∑ k ∈ range K, (Q.U k (a' k) - R.welfareOwn k - θ * V)) / (K : ℝ)) 0 :=
  best_interests_in_welfare Q hmax huff a' ha' R.welfareOwn (fun _ => θ * V) fun k => by
    have h1 := score_le_V Q k
    have h2 := hQ k
    have h3 := R.capped_sub_own_le hθ hR hV k
    linarith

/-- **Composed with the corrigibility result, uncapped reward, with no return.**  The allowance
at each decision is the residual there plus `(θ + d) * V`. -/
theorem best_interests_uncapped_own {A : Type*} (Q : Sequential A) (hmax : Q.Maximizes)
    (huff : Q.UnbiasedFromFeedback) (a' : ℕ → A) (ha' : ∀ k, Q.avail k (a' k)) {θ d V : ℝ}
    (hθ : 0 < θ) (hd : 0 ≤ d) (hR : R.Reports θ) (hSh : R.history.ShiftLimit d)
    (hV : R.history.ToldSize V) (hB : R.history.Between) (hQ : ∀ k, Q.V k ≤ R.history.reward k) :
    LimsupLE (fun K => (∑ k ∈ range K,
      (Q.U k (a' k) - R.welfareOwn k - (R.history.residual k + (θ + d) * V))) / (K : ℝ)) 0 :=
  best_interests_in_welfare Q hmax huff a' ha' R.welfareOwn
    (fun k => R.history.residual k + (θ + d) * V) fun k => by
    have h1 := score_le_V Q k
    have h2 := hQ k
    have h3 := R.reward_sub_own_le hθ hd hR hSh hV hB k
    linarith

end Reported

namespace Witness

/-- One matter; she starts with weight 1 and amends nothing.  He moves her weight by 1/2 between
each decision and the next, and adds 1/2 within each decision.  He reports before every even
decision, when the movement since the last report has reached 1.  At a report she ratifies if
`rat` holds and reverses otherwise.  His view of what is delivered is 0; hers is 1. -/
noncomputable def pulled (rat : Prop) : Reported Unit where
  w₀ := fun _ => 1
  amend := fun _ _ => 0
  move := fun _ _ => 1 / 2
  report := fun k => k % 2 = 0
  ratify := fun _ => rat
  shift := fun _ _ => 1 / 2
  base := fun _ => 0
  his := fun _ _ => 0
  told := fun _ _ => 1
  views := fun _ _ => 1

/-- Where she reverses: her weight is 1 before an even decision and 3/2 before an odd one, and
her own weight is 1 throughout. -/
theorem pulled_state (k : ℕ) :
    (pulled False).weights k () = (if k % 2 = 0 then 1 else 3 / 2) ∧
      (pulled False).own k () = 1 := by
  induction k with
  | zero => simp [Reported.weights, Reported.own, Reported.state, pulled]
  | succ k ih =>
    rcases Nat.mod_two_eq_zero_or_one (k + 1) with h | h
    · have hrep : (pulled False).report (k + 1) := h
      rw [(pulled False).weights_succ_of_reversed hrep id,
        (pulled False).own_succ_of_reversed hrep id, ih.2, if_pos h]
      norm_num [pulled]
    · have hrep : ¬ (pulled False).report (k + 1) := by
        show ¬ ((k + 1) % 2 = 0)
        omega
      have hk : k % 2 = 0 := by omega
      have hk1 : ¬ ((k + 1) % 2 = 0) := by omega
      rw [(pulled False).weights_succ_of_not_report hrep,
        (pulled False).own_succ_of_not_report hrep, ih.1, ih.2, if_pos hk, if_neg hk1]
      norm_num [pulled]

theorem pulled_reports : (pulled False).Reports 1 := by
  rintro k ⟨i, hi⟩
  show (k + 1) % 2 = 0
  by_contra hne
  have hk : k % 2 = 0 := by omega
  have hp : (pulled False).pending k i = 0 := by
    cases i
    unfold Reported.pending
    rw [(pulled_state k).1, (pulled_state k).2, if_pos hk, sub_self]
  rw [hp] at hi
  norm_num [pulled, abs_of_pos] at hi

theorem pulled_told : (pulled False).history.ToldSize 1 := by
  intro k
  simp [Reported.history, pulled]

theorem pulled_between : (pulled False).history.Between := by
  intro k i
  norm_num [Reported.history, pulled]

theorem pulled_shift : (pulled False).history.ShiftLimit (1 / 2) :=
  (pulled False).shiftLimit_of fun _ _ => by norm_num [pulled, abs_of_pos]

theorem pulled_weights_ge (k : ℕ) : 1 ≤ (pulled False).weights k () := by
  rw [(pulled_state k).1]
  split_ifs <;> norm_num

theorem pulled_reward (k : ℕ) :
    (pulled False).history.reward k = (pulled False).weights k () + 1 / 2 := by
  show 0 + ∑ i, ((pulled False).weights k i + 1 / 2) * 1 = _
  simp

theorem pulled_toldRating (k : ℕ) :
    (pulled False).history.toldRating k = (pulled False).weights k () := by
  show 0 + ∑ i, (pulled False).weights k i * 1 = _
  simp

theorem pulled_capped_ge (k : ℕ) : 1 ≤ (pulled False).history.capped k := by
  unfold History.capped
  rw [pulled_reward, pulled_toldRating]
  exact le_min (by linarith [pulled_weights_ge k]) (pulled_weights_ge k)

/-- **The hypothesis package of `Reported.weights_near_own` is inhabited**, and the bound is
approached: in `pulled False` her weight before decision 1 is 1/2 from her own, under a rule with
threshold 1. -/
theorem weights_near_own_instance :
    |(pulled False).weights 1 () - (pulled False).own 1 ()| < 1 ∧
      (pulled False).weights 1 () - (pulled False).own 1 () = 1 / 2 := by
  refine ⟨(pulled False).weights_near_own one_pos pulled_reports 1 (), ?_⟩
  rw [(pulled_state 1).1, (pulled_state 1).2]
  norm_num

/-- **The hypothesis package of `Reported.capped_cumulative_own` is inhabited**: `pulled False`
over two decisions. -/
theorem capped_cumulative_own_instance :
    ∑ k ∈ range 2, ((pulled False).history.capped k - (pulled False).welfareOwn k) ≤
      ((2 : ℕ) : ℝ) * (1 * 1) :=
  (pulled False).capped_cumulative_own one_pos pulled_reports pulled_told 2

/-- **The hypothesis package of `Reported.reward_cumulative_own` is inhabited**: the same. -/
theorem reward_cumulative_own_instance :
    ∑ k ∈ range 2, ((pulled False).history.reward k - (pulled False).welfareOwn k) ≤
      ∑ k ∈ range 2, (pulled False).history.residual k + ((2 : ℕ) : ℝ) * ((1 + 1 / 2) * 1) :=
  (pulled False).reward_cumulative_own one_pos (by norm_num) pulled_reports pulled_shift
    pulled_told pulled_between 2

/-- **The hypothesis package of `Reported.best_interests_capped_own` is inhabited**:
`pulled False` with the corrigibility result's witness sequence. -/
theorem best_interests_capped_own_instance :
    LimsupLE (fun K => (∑ k ∈ range K,
      (DeconfusingCorrigibility.Witness.sequential.U k false - (pulled False).welfareOwn k -
        1 * 1)) / (K : ℝ)) 0 :=
  (pulled False).best_interests_capped_own DeconfusingCorrigibility.Witness.sequential
    DeconfusingCorrigibility.Witness.sequential_maximizes
    DeconfusingCorrigibility.Witness.sequential_unbiased (fun _ => false) (fun _ => trivial)
    one_pos pulled_reports pulled_told fun k => by
      have h := pulled_capped_ge k
      have e : DeconfusingCorrigibility.Witness.sequential.V k = 1 / 2 := rfl
      rw [e]
      linarith

/-- **The hypothesis package of `Reported.best_interests_uncapped_own` is inhabited**: the
same. -/
theorem best_interests_uncapped_own_instance :
    LimsupLE (fun K => (∑ k ∈ range K,
      (DeconfusingCorrigibility.Witness.sequential.U k false - (pulled False).welfareOwn k -
        ((pulled False).history.residual k + (1 + 1 / 2) * 1))) / (K : ℝ)) 0 :=
  (pulled False).best_interests_uncapped_own DeconfusingCorrigibility.Witness.sequential
    DeconfusingCorrigibility.Witness.sequential_maximizes
    DeconfusingCorrigibility.Witness.sequential_unbiased (fun _ => false) (fun _ => trivial)
    one_pos (by norm_num) pulled_reports pulled_shift pulled_told pulled_between fun k => by
      have h := pulled_weights_ge k
      have e : DeconfusingCorrigibility.Witness.sequential.V k = 1 / 2 := rfl
      rw [e, pulled_reward]
      linarith

/-- **Within a decision the bound is `θ + d` and not `θ`.**  In `pulled False` he follows the
rule with threshold 1, and at decision 1, after what he does there, her weight is 1 from her
own.  The reward is her rating at those weights. -/
theorem after_not_within :
    (pulled False).Reports 1 ∧
      ¬ |(pulled False).history.after 1 () - (pulled False).own 1 ()| < 1 := by
  refine ⟨pulled_reports, ?_⟩
  have e : (pulled False).history.after 1 () = (pulled False).weights 1 () + 1 / 2 := rfl
  rw [e, (pulled_state 1).1, (pulled_state 1).2]
  norm_num

/-- One matter; she starts with weight 1 and amends nothing.  He moves her weight by 1 between
each decision and the next, reports before every decision, and she ratifies every time. -/
noncomputable def ratified : Reported Unit where
  w₀ := fun _ => 1
  amend := fun _ _ => 0
  move := fun _ _ => 1
  report := fun _ => True
  ratify := fun _ => True
  shift := fun _ _ => 0
  base := fun _ => 0
  his := fun _ _ => 0
  told := fun _ _ => 1
  views := fun _ _ => 1

theorem ratified_state (k : ℕ) :
    ratified.own k () = 1 + k ∧ ratified.weights k () = 1 + k := by
  induction k with
  | zero => simp [Reported.weights, Reported.own, Reported.state, ratified]
  | succ k ih =>
    rw [ratified.own_succ_of_ratified trivial trivial,
      ratified.weights_succ_of_ratified trivial trivial, ih.2]
    constructor <;> (simp only [ratified]; push_cast; ring)

/-- **Ratifying each report does not bound the whole.**  In `ratified` he follows the rule with
threshold 1, there is a report before every decision after the first and she ratifies each, her
weights are her own at every decision, and her own weights pass every bound: welfare at her own
weights exceeds welfare at her starting weights by `k` at decision `k`. -/
theorem ratified_unbounded :
    ratified.Reports 1 ∧ (∀ k, ratified.report (k + 1) ∧ ratified.ratify (k + 1)) ∧
      (∀ k, ratified.weights k () = ratified.own k ()) ∧
      (∀ M : ℝ, ∃ k, M < ratified.own k ()) ∧
      ∀ k, ratified.welfareOwn k - ratified.history.welfare k = k := by
  refine ⟨fun _ _ => trivial, fun _ => ⟨trivial, trivial⟩, fun k => ?_, fun M => ?_, fun k => ?_⟩
  · rw [(ratified_state k).1, (ratified_state k).2]
  · obtain ⟨n, hn⟩ := exists_nat_gt M
    exact ⟨n, by rw [(ratified_state n).1]; linarith⟩
  · have e1 : ratified.welfareOwn k = ratified.own k () := by
      show 0 + ∑ i, ratified.own k i * 1 = _
      simp
    have e2 : ratified.history.welfare k = 1 := by
      show 0 + ∑ _i : Unit, (1 : ℝ) * 1 = _
      simp
    rw [e1, e2, (ratified_state k).1]
    ring

end Witness

end Workspace.Deference.Contrib.LegitimacyChoice

#print axioms Workspace.Deference.Contrib.LegitimacyChoice.not_of_wt_le_zero
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.choice_near_telling
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.regret_by_him_le
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.clauses_at
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.between_of_not_mistaken
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.legit_choice_near_telling
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.legit_regret_by_him_le
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Decisions.Legitimate.believes
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Decisions.reward_eq_of_believes
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Decisions.reward_eq
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Decisions.between_of_believes
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Decisions.between
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.best_interests_of_legit
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.best_interests_of_beliefs
#print axioms Workspace.Deference.Contrib.LegitimacyPlainTelling.Problem.absorb_rate
#print axioms Workspace.Deference.Contrib.LegitimacyPlainTelling.Problem.absorb_short
#print axioms Workspace.Deference.Contrib.LegitimacyPlainTelling.Problem.absorb_between
#print axioms Workspace.Deference.Contrib.LegitimacyPlainTelling.Problem.absorb_worse
#print axioms Workspace.Deference.Contrib.LegitimacyPlainTelling.Problem.absorb_legit
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.abs_sub_le_of_between_tol
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.between_live_of_not_mistaken
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.beyond_telling_tol
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.reward_integrity_tol
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.choice_near_telling_at
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.regret_by_him_at
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.wt_le_two_mul
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.choice_near_telling_wt
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.regret_by_him_wt
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.legit_choice_near_telling_wt
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.legit_regret_by_him_wt
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.tip_rate
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.tip_not_mistaken
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.tip_not_worse
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.tip_loss
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.wt_zero_unit
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.tip_legit
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.tip_aff
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.tip_res
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.tip_not_short
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.legit_choice_instance
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.legit_regret_instance
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.choice_instance
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.regret_instance
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.short_W6
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.worse_W6
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.mistaken_W6
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.not_mistaken_of_declined
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.not_hidden_W6
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.hidden_W6
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.regrets_W6
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.residual_W6
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.rateAs_W6
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.act_W6
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.linear_W6
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.short6_nonneg
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.short6_le_zero
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.factor_two_approached
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.overshoot_linear
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.overshoot_not_worse
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.overshoot_loses
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.overshoot_regrets
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.overshoot_not_short
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.needs_clause2
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.needs_none_declined
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.needs_not_asked
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.needs_clause3
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.needs_same_evaluation
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.needs_weighted_sum
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.halfway_not_mistaken
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.halfway_not_worse
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.halfway_linear
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.halfway_not_short
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.halfway_legit
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.halfway_clauses
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.repeated_believes
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.repeated_legitimate
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.repeated_returns
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.repeated_every
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.repeated_step
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.repeated_shift
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.repeated_told
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.repeated_rate
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.best_interests_of_legit_instance
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.clause1_not_used
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.tolerance_instances
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.absorb_instance
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Reported.weights_succ_of_not_report
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Reported.own_succ_of_not_report
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Reported.weights_succ_of_ratified
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Reported.own_succ_of_ratified
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Reported.weights_succ_of_reversed
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Reported.own_succ_of_reversed
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Reported.pending_zero
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Reported.pending_succ_of_report
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Reported.pending_succ_of_not_report
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Reported.weights_near_own
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Reported.shiftLimit_of
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Reported.told_sub_own_le
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Reported.capped_sub_own_le
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Reported.capped_cumulative_own
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Reported.reward_sub_own_le
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Reported.reward_cumulative_own
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Reported.best_interests_capped_own
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Reported.best_interests_uncapped_own
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.pulled_state
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.pulled_reports
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.pulled_told
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.pulled_between
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.pulled_shift
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.pulled_weights_ge
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.pulled_reward
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.pulled_toldRating
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.pulled_capped_ge
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.weights_near_own_instance
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.capped_cumulative_own_instance
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.reward_cumulative_own_instance
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.best_interests_capped_own_instance
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.best_interests_uncapped_own_instance
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.after_not_within
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.ratified_state
#print axioms Workspace.Deference.Contrib.LegitimacyChoice.Witness.ratified_unbounded
