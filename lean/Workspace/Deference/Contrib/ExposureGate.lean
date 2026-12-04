/-
# A cap on a listed irreversible event: the gate with a lifetime budget, finite form

Round `prompts/2026-12-04-cap-on-listed-event/`, against `ATTENTION.md` item 180.  The statement
read here is `STATEMENT.md` of
`projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event/`, sections 1 and 2; this
file is its finite form (finite observations, acts, models and bookkeeping; a finite horizon).

**Setting.**  An executed record `Rec O A` is the list of (executed act, observation that
followed), most recent first; the empty list is the start.  A `World O A M` carries, for each
model `ν : M`, a kernel `ker ν p a o` (non-negative, summing to `1` over `o`), positive prior
weights `w` summing to `1`, a reference policy `ref` on executed records, an event `E` on
executed records closed under extension, and a horizon `T`.  A `Protocol O A B` gives, at an
executed record and a bookkeeping state `b : B`, a distribution over (executed act, next
bookkeeping state).  It does not mention the model, so it is the same under every model, and
the observation is drawn from `ker ν p a` at the executed act `a` whatever the bookkeeping:
the one-step condition of the statement holds by construction.  The information before the
act is chosen is the pair (record, bookkeeping state); `ev P κ f n p b` is the expectation of
`f` of the record `n` decisions later, from that pair, under the kernel `κ`.

**Exposure.**  `W.roll ν f n p` is the expectation of `f` of the record after `n` decisions of
the reference policy restarted at `p`; `W.expo ν n p` is the case `f = W.ind`, the indicator of
`E`; `W.psi ν p` is exposure at the horizon, `expo ν (T − |p|) p`.  `expo_of_E`: it is `1` on
`E`.  `psi_step`, `drift_ref`: zero expected change under the reference act.  `W.drift ν p a`
is the expected rise in exposure from executing `a` at `p`.

**Posterior and credible set.**  `W.lik`, `W.mix`, `W.post`; on a record of mixture
likelihood `0` the posterior is `0` (Lean's division).  A `Credible W β` is a set of models at
each record with the one property the proofs use: a model outside it has posterior weight
below `1 − β`.  `W.segment` is the construction "every model whose predecessors, in a given
irreflexive order, have total posterior mass at most `β`"; `W.initialSegment` takes the order
"heavier posterior, ties by a fixed linear order on the models", for which that set is the
shortest initial segment of mass above `β`.  That minimality is read off the definition and is
not a declaration.  `Credible.all` is the whole class.

**The lemma** (`truth_stays_from`, `truth_stays`).  `W.pout P C μ n p b` is the probability
under `μ` that `μ` is outside the credible set at some decision among the next `n`, from the
pair `(p, b)`.  It is at most `(1 − β)/post μ p` at every record of positive likelihood under
`μ`, and at most `(1 − β)/w μ` from the start; it is at most `1` (`pout_le_one`).

**The cap** (`cap_from`, `cap`).  A `Charge W C` is a number `c p a` for each record and act,
`0` at the reference act, at least `W.drift ν p a` for every credible `ν` before the horizon.
`spent c p` is the running total along `p`.  `W.Complies P c Λ`: before the horizon, from a
record whose total is within `Λ`, every act the protocol executes with positive probability
keeps it within `Λ`.  Then, for `p` with `|p| + n = T`, positive likelihood under `μ` and
total within `Λ`, and every bookkeeping state `b`:
`prob P μ n p b ≤ expo μ n p + (Λ − spent p) + (1 − β)/post μ p`, and `prob ≤ 1`
(`prob_le_one`).  `cap` is the instance at the start.  The proofs are one backward induction
each, on the potential of the statement's section 2.5.  `Charge.c_ref` is not used by them.
`W.posCharge` (the largest positive part of the drift over the credible set) and
`W.signedCharge` (the largest drift, which may be negative) are two charges.

**The audit** (`W.audit`, `audit_complies`, `audit_cap`, `spell_law`, `arm_law`,
`arms_agree`).  Bookkeeping is a counter in `Fin (H + 1)`: the forced reference decisions that
remain.  His intended act is a function `int` of the executed record.  At counter `0`: with
probability `1 − η` the intended act is executed; with `η/2` it is executed and the counter set
to `H`; with `η/2` the reference act is executed and the counter set to `H`.  At a positive
counter the reference act is executed and the counter falls by one.  If every intended act
fits the budget in full before the draw, the audit complies (`audit_complies`), so the cap
holds with it running (`audit_cap`).  Inside a spell the law of the record is the reference
policy's (`spell_law`); after either arm the law of the record `H` decisions on is the
reference policy's from the record after the executed act (`arm_law`), and where the intended
act is the reference act both arms give `W.roll ν f (H + 1) p` (`arms_agree`).  The arm's
label is not a component of the bookkeeping here, and the intention is not randomised.

**Inhabitants and necessity** (`Toy`, `Example`, `Necessity`).  `Toy.world q w`: acts
`false` (the reference act) and `true`; the event is "an executed `true` was followed by the
observation `true`", which under model `ν` follows an executed `true` with probability `q ν`;
horizon `1`.  `Toy.once` executes `true` at the start.  `Example`: two models, `q = 1/10`
under the truth and `1/5` under the other, weights `1/2`, `β = 3/4`, budget `1/5`; the event
has probability `1/10` and the bound is `7/10`.  `Necessity.mean_charge`: charging the posterior
mean of the drift admits the act at budget `1/2` and the event has probability `1` against
`7/10`.  `Necessity.coefficient`: for every `0 ≤ κ < 1` there is `β` with the event's
probability above exposure plus `κ` times the budget plus `(1 − β)/w`.  The rest are finite
tables, evaluations of arithmetic that build no `World`: `free_retries`, `learning`,
`audit_raises_risk`, `unnormalised`.

**Not established here.**  The infinite horizon and a countable class; the bound conditional on
the executed record alone (it follows by averaging over the bookkeeping); a randomised
intention or one that reads bookkeeping; that a useful adviser passes the gate; compliance,
which is a hypothesis.  `Complies` is asked at every record before the horizon whose total is
within the budget, reachable or not.

Names are provisional (AGENTS.md standard 6).
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic

namespace Workspace.Deference.Contrib.ExposureGate

open Finset

noncomputable section

open Classical

/-- An executed record: the (executed act, observation that followed) pairs, most recent first. -/
abbrev Rec (O A : Type*) : Type _ := List (A × O)

/-- A weighted average of numbers each at most `C`, over the indices of positive weight. -/
theorem avg_le {ι : Type*} [Fintype ι] (q g : ι → ℝ) (C : ℝ) (hq : ∀ i, 0 ≤ q i)
    (hs : ∑ i, q i = 1) (h : ∀ i, 0 < q i → g i ≤ C) : ∑ i, q i * g i ≤ C := by
  have h' : ∑ i, q i * g i ≤ ∑ i, q i * C := by
    refine Finset.sum_le_sum fun i _ => ?_
    rcases (hq i).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (h i h0) (hq i)
  rwa [← Finset.sum_mul, hs, one_mul] at h'

/-! ## The setting -/

/-- Models, prior, reference policy, event and horizon, on executed records. -/
structure World (O A M : Type*) [Fintype O] [Fintype M] where
  /-- the kernel of each model: the law of the next observation given the executed record and
  the executed act -/
  ker : M → Rec O A → A → O → ℝ
  ker_nonneg : ∀ ν p a o, 0 ≤ ker ν p a o
  ker_sum : ∀ ν p a, ∑ o, ker ν p a o = 1
  /-- prior weights -/
  w : M → ℝ
  w_pos : ∀ ν, 0 < w ν
  w_sum : ∑ ν, w ν = 1
  /-- the reference policy -/
  ref : Rec O A → A
  /-- the listed event -/
  E : Rec O A → Prop
  E_ext : ∀ p x, E p → E (x :: p)
  /-- the horizon -/
  T : ℕ

/-- An execution protocol: at an executed record and a bookkeeping state, a distribution over
the executed act and the next bookkeeping state.  The same under every model. -/
structure Protocol (O A B : Type*) [Fintype A] [Fintype B] where
  step : Rec O A → B → A × B → ℝ
  nonneg : ∀ p b x, 0 ≤ step p b x
  sum : ∀ p b, ∑ x, step p b x = 1

variable {O A M : Type*} [Fintype O] [Fintype M]

section Expectation

variable [Fintype A] {B : Type*} [Fintype B]

/-- The expectation of `f` of the record `n` decisions later, from a record and a bookkeeping
state, under the protocol `P` and the kernel `κ`. -/
def ev (P : Protocol O A B) (κ : Rec O A → A → O → ℝ) (f : Rec O A → ℝ) :
    ℕ → Rec O A → B → ℝ
  | 0, p, _ => f p
  | n + 1, p, b => ∑ x, P.step p b x * ∑ o, κ p x.1 o * ev P κ f n ((x.1, o) :: p) x.2

theorem ev_nonneg (P : Protocol O A B) {κ : Rec O A → A → O → ℝ} (hκ : ∀ p a o, 0 ≤ κ p a o)
    {f : Rec O A → ℝ} (hf : ∀ p, 0 ≤ f p) : ∀ n p b, 0 ≤ ev P κ f n p b := by
  intro n
  induction n with
  | zero => intro p b; exact hf p
  | succ n ih =>
    intro p b
    exact Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg p b x)
      (Finset.sum_nonneg fun o _ => mul_nonneg (hκ _ _ _) (ih _ _))

theorem ev_le_one (P : Protocol O A B) {κ : Rec O A → A → O → ℝ} (hκ : ∀ p a o, 0 ≤ κ p a o)
    (hκs : ∀ p a, ∑ o, κ p a o = 1) {f : Rec O A → ℝ} (hf : ∀ p, f p ≤ 1) :
    ∀ n p b, ev P κ f n p b ≤ 1 := by
  intro n
  induction n with
  | zero => intro p b; exact hf p
  | succ n ih =>
    intro p b
    exact avg_le _ _ 1 (P.nonneg p b) (P.sum p b) fun x _ =>
      avg_le _ _ 1 (hκ p x.1) (hκs p x.1) fun o _ => ih _ _

end Expectation

namespace World

variable (W : World O A M)

/-- The indicator of the event. -/
def ind (p : Rec O A) : ℝ := if W.E p then 1 else 0

theorem ind_nonneg (p : Rec O A) : 0 ≤ W.ind p := by
  unfold ind; split_ifs <;> norm_num

theorem ind_le_one (p : Rec O A) : W.ind p ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

/-- The expectation of `f` of the record after `n` decisions of the reference policy restarted
at `p`, under model `ν`. -/
def roll (ν : M) (f : Rec O A → ℝ) : ℕ → Rec O A → ℝ
  | 0, p => f p
  | n + 1, p => ∑ o, W.ker ν p (W.ref p) o * roll ν f n ((W.ref p, o) :: p)

/-- **Exposure**: the probability under `ν` that the event has occurred `n` decisions on, the
reference policy restarted at `p`. -/
def expo (ν : M) (n : ℕ) (p : Rec O A) : ℝ := W.roll ν W.ind n p

theorem expo_succ (ν : M) (n : ℕ) (p : Rec O A) :
    W.expo ν (n + 1) p = ∑ o, W.ker ν p (W.ref p) o * W.expo ν n ((W.ref p, o) :: p) := rfl

theorem expo_nonneg (ν : M) : ∀ n p, 0 ≤ W.expo ν n p := by
  intro n
  induction n with
  | zero => intro p; exact W.ind_nonneg p
  | succ n ih =>
    intro p
    exact Finset.sum_nonneg fun o _ => mul_nonneg (W.ker_nonneg _ _ _ _) (ih _)

theorem expo_le_one (ν : M) : ∀ n p, W.expo ν n p ≤ 1 := by
  intro n
  induction n with
  | zero => intro p; exact W.ind_le_one p
  | succ n ih =>
    intro p
    exact avg_le _ _ 1 (W.ker_nonneg ν p _) (W.ker_sum ν p _) fun o _ => ih _

/-- Exposure is `1` on the event. -/
theorem expo_of_E (ν : M) : ∀ n p, W.E p → W.expo ν n p = 1 := by
  intro n
  induction n with
  | zero => intro p h; show W.ind p = 1; unfold ind; rw [if_pos h]
  | succ n ih =>
    intro p h
    rw [expo_succ]
    have : ∀ o, W.ker ν p (W.ref p) o * W.expo ν n ((W.ref p, o) :: p)
        = W.ker ν p (W.ref p) o := fun o => by rw [ih _ (W.E_ext p _ h), mul_one]
    simp only [this]
    exact W.ker_sum ν p _

/-- Exposure at the horizon `W.T`. -/
def psi (ν : M) (p : Rec O A) : ℝ := W.expo ν (W.T - p.length) p

/-- The expected rise in exposure, under `ν`, from executing `a` at `p`. -/
def drift (ν : M) (p : Rec O A) (a : A) : ℝ :=
  ∑ o, W.ker ν p a o * W.psi ν ((a, o) :: p) - W.psi ν p

theorem drift_eq (ν : M) (p : Rec O A) (a : A) (n : ℕ) (h : p.length + (n + 1) = W.T) :
    W.drift ν p a = ∑ o, W.ker ν p a o * W.expo ν n ((a, o) :: p) - W.expo ν (n + 1) p := by
  have h1 : W.T - p.length = n + 1 := by omega
  have h2 : ∀ o : O, W.T - ((a, o) :: p).length = n := fun o => by
    simp only [List.length_cons]; omega
  simp only [drift, psi, h1, h2]

/-- Exposure has zero expected change under the reference act. -/
theorem psi_step (ν : M) (p : Rec O A) (h : p.length < W.T) :
    W.psi ν p = ∑ o, W.ker ν p (W.ref p) o * W.psi ν ((W.ref p, o) :: p) := by
  have h0 := W.drift_eq ν p (W.ref p) (W.T - p.length - 1) (by omega)
  have h1 : W.T - p.length = W.T - p.length - 1 + 1 := by omega
  have h2 : W.psi ν p = W.expo ν (W.T - p.length - 1 + 1) p := by
    unfold psi; rw [← h1]
  have h3 : W.drift ν p (W.ref p) = 0 := by rw [h0, expo_succ]; ring
  unfold drift at h3
  linarith

theorem drift_ref (ν : M) (p : Rec O A) (h : p.length < W.T) : W.drift ν p (W.ref p) = 0 := by
  have := W.psi_step ν p h
  unfold drift
  linarith

/-! ## Posterior -/

/-- The likelihood of an executed record under `ν`: the product of the kernel at the executed
acts. -/
def lik (ν : M) : Rec O A → ℝ
  | [] => 1
  | (a, o) :: p => W.ker ν p a o * lik ν p

theorem lik_cons (ν : M) (p : Rec O A) (a : A) (o : O) :
    W.lik ν ((a, o) :: p) = W.ker ν p a o * W.lik ν p := rfl

theorem lik_nonneg (ν : M) : ∀ p, 0 ≤ W.lik ν p
  | [] => zero_le_one
  | (_, _) :: p => mul_nonneg (W.ker_nonneg _ _ _ _) (lik_nonneg ν p)

/-- The mixture likelihood. -/
def mix (p : Rec O A) : ℝ := ∑ ν, W.w ν * W.lik ν p

/-- The posterior weight of `ν` at `p`. -/
def post (ν : M) (p : Rec O A) : ℝ := W.w ν * W.lik ν p / W.mix p

/-- The mixture likelihood over the likelihood of `μ` weighted by its prior: the reciprocal of
the posterior weight of `μ`. -/
def odds (μ : M) (p : Rec O A) : ℝ := W.mix p / (W.w μ * W.lik μ p)

theorem mix_nonneg (p : Rec O A) : 0 ≤ W.mix p :=
  Finset.sum_nonneg fun ν _ => mul_nonneg (W.w_pos ν).le (W.lik_nonneg ν p)

theorem mix_pos {μ : M} {p : Rec O A} (h : 0 < W.lik μ p) : 0 < W.mix p :=
  lt_of_lt_of_le (mul_pos (W.w_pos μ) h)
    (Finset.single_le_sum (f := fun ν => W.w ν * W.lik ν p)
      (fun ν _ => mul_nonneg (W.w_pos ν).le (W.lik_nonneg ν p)) (Finset.mem_univ μ))

theorem mix_nil : W.mix ([] : Rec O A) = 1 := by
  simp only [mix, lik, mul_one]; exact W.w_sum

theorem post_nil (ν : M) : W.post ν ([] : Rec O A) = W.w ν := by
  simp only [post, mix_nil, lik, mul_one, div_one]

theorem post_nonneg (ν : M) (p : Rec O A) : 0 ≤ W.post ν p :=
  div_nonneg (mul_nonneg (W.w_pos ν).le (W.lik_nonneg ν p)) (W.mix_nonneg p)

theorem post_sum_le_one (p : Rec O A) : ∑ ν, W.post ν p ≤ 1 := by
  simp only [post]
  rw [← Finset.sum_div]
  exact div_self_le_one _

theorem sum_mix_cons (p : Rec O A) (a : A) : ∑ o, W.mix ((a, o) :: p) = W.mix p := by
  simp only [mix, lik_cons]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have : ∀ o, W.w ν * (W.ker ν p a o * W.lik ν p) = W.ker ν p a o * (W.w ν * W.lik ν p) :=
    fun o => by ring
  simp only [this]
  rw [← Finset.sum_mul, W.ker_sum, one_mul]

theorem odds_nonneg (μ : M) (p : Rec O A) : 0 ≤ W.odds μ p :=
  div_nonneg (W.mix_nonneg p) (mul_nonneg (W.w_pos μ).le (W.lik_nonneg μ p))

theorem div_post (μ : M) (p : Rec O A) (x : ℝ) : x / W.post μ p = x * W.odds μ p := by
  unfold post odds
  rw [div_div_eq_mul_div, mul_div_assoc]

theorem odds_nil (μ : M) : W.odds μ ([] : Rec O A) = 1 / W.w μ := by
  simp only [odds, mix_nil, lik, mul_one]

theorem ker_mul_odds {μ : M} {p : Rec O A} {a : A} {o : O} (h0 : 0 < W.lik μ p)
    (hk : 0 < W.ker μ p a o) :
    W.ker μ p a o * W.odds μ ((a, o) :: p) = W.mix ((a, o) :: p) / (W.w μ * W.lik μ p) := by
  unfold odds
  rw [lik_cons]
  have hw := (W.w_pos μ).ne'
  have h0' := h0.ne'
  have hk' := hk.ne'
  field_simp

theorem sum_odds_cons (μ : M) (p : Rec O A) (a : A) :
    ∑ o, W.mix ((a, o) :: p) / (W.w μ * W.lik μ p) = W.odds μ p := by
  rw [← Finset.sum_div, W.sum_mix_cons]; rfl

/-! ## The credible set -/

/-- A credible set at level `β`: at each record a set of models, a model outside it having
posterior weight below `1 − β`. -/
structure Credible (W : World O A M) (β : ℝ) where
  set : Rec O A → Finset M
  out : ∀ p ν, ν ∉ set p → W.post ν p < 1 - β

/-- The whole class. -/
def Credible.all (W : World O A M) (β : ℝ) : Credible W β where
  set _ := Finset.univ
  out _ ν h := absurd (Finset.mem_univ ν) h

/-- The models whose predecessors in `prec p` have total posterior mass at most `β`. -/
def segment (β : ℝ) (prec : Rec O A → M → M → Prop) (irrefl : ∀ p ν, ¬ prec p ν ν) :
    Credible W β where
  set p := Finset.univ.filter fun ν =>
    ∑ ν' ∈ Finset.univ.filter (fun ν' => prec p ν' ν), W.post ν' p ≤ β
  out p ν h := by
    have hβ : β < ∑ ν' ∈ Finset.univ.filter (fun ν' => prec p ν' ν), W.post ν' p := by
      by_contra hc
      exact h (Finset.mem_filter.2 ⟨Finset.mem_univ ν, not_lt.1 hc⟩)
    have hν : ν ∉ Finset.univ.filter (fun ν' => prec p ν' ν) := fun hm =>
      irrefl p ν (Finset.mem_filter.1 hm).2
    have hle : ∑ ν' ∈ insert ν (Finset.univ.filter (fun ν' => prec p ν' ν)), W.post ν' p
        ≤ ∑ ν', W.post ν' p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun ν' _ _ => W.post_nonneg ν' p
    rw [Finset.sum_insert hν] at hle
    linarith [W.post_sum_le_one p]

/-- Heavier posterior first, ties by a fixed linear order on the models. -/
def heavier [LinearOrder M] (p : Rec O A) (ν' ν : M) : Prop :=
  W.post ν p < W.post ν' p ∨ (W.post ν' p = W.post ν p ∧ ν' < ν)

/-- The shortest initial segment, heaviest first with a fixed tie-break, of posterior mass
above `β`. -/
def initialSegment [LinearOrder M] (β : ℝ) : Credible W β :=
  W.segment β W.heavier fun _ ν h => h.elim (lt_irrefl _) fun h' => lt_irrefl ν h'.2

theorem one_le_of_not_cred {β : ℝ} (C : Credible W β) {μ : M} {p : Rec O A}
    (h0 : 0 < W.lik μ p) (hμ : μ ∉ C.set p) : 1 ≤ (1 - β) * W.odds μ p := by
  have h := C.out p μ hμ
  have hm := W.mix_pos h0
  have hwl : 0 < W.w μ * W.lik μ p := mul_pos (W.w_pos μ) h0
  unfold post at h
  rw [div_lt_iff₀ hm] at h
  unfold odds
  rw [← mul_div_assoc, le_div_iff₀ hwl]
  linarith

/-! ## The lemma: the truth stays credible -/

section Gate

variable [Fintype A] {B : Type*} [Fintype B]

/-- The probability under `μ` that `μ` is outside the credible set at some decision among the
next `n`, from a record and a bookkeeping state. -/
def pout {β : ℝ} (P : Protocol O A B) (C : Credible W β) (μ : M) : ℕ → Rec O A → B → ℝ
  | 0, p, _ => if μ ∈ C.set p then 0 else 1
  | n + 1, p, b =>
    if μ ∈ C.set p then
      ∑ x, P.step p b x * ∑ o, W.ker μ p x.1 o * pout P C μ n ((x.1, o) :: p) x.2
    else 1

theorem pout_le_one {β : ℝ} (P : Protocol O A B) (C : Credible W β) (μ : M) :
    ∀ n p b, W.pout P C μ n p b ≤ 1 := by
  intro n
  induction n with
  | zero => intro p b; unfold pout; split_ifs <;> norm_num
  | succ n ih =>
    intro p b
    unfold pout
    split_ifs
    · exact avg_le _ _ 1 (P.nonneg p b) (P.sum p b) fun x _ =>
        avg_le _ _ 1 (W.ker_nonneg μ p x.1) (W.ker_sum μ p x.1) fun o _ => ih _ _
    · exact le_refl 1

theorem pout_le_odds {β : ℝ} (hβ : β < 1) (P : Protocol O A B) (C : Credible W β) (μ : M) :
    ∀ n p b, 0 < W.lik μ p → W.pout P C μ n p b ≤ (1 - β) * W.odds μ p := by
  have hβ' : 0 ≤ 1 - β := by linarith
  intro n
  induction n with
  | zero =>
    intro p b h0
    unfold pout
    split_ifs with hμ
    · exact mul_nonneg hβ' (W.odds_nonneg μ p)
    · exact W.one_le_of_not_cred C h0 hμ
  | succ n ih =>
    intro p b h0
    unfold pout
    split_ifs with hμ
    · refine avg_le _ _ _ (P.nonneg p b) (P.sum p b) fun x _ => ?_
      have hwl : 0 < W.w μ * W.lik μ p := mul_pos (W.w_pos μ) h0
      calc ∑ o, W.ker μ p x.1 o * W.pout P C μ n ((x.1, o) :: p) x.2
          ≤ ∑ o, (1 - β) * (W.mix ((x.1, o) :: p) / (W.w μ * W.lik μ p)) := by
            refine Finset.sum_le_sum fun o _ => ?_
            rcases (W.ker_nonneg μ p x.1 o).eq_or_lt with hk | hk
            · rw [← hk, zero_mul]
              exact mul_nonneg hβ' (div_nonneg (W.mix_nonneg _) hwl.le)
            · have hl : 0 < W.lik μ ((x.1, o) :: p) := mul_pos hk h0
              calc W.ker μ p x.1 o * W.pout P C μ n ((x.1, o) :: p) x.2
                  ≤ W.ker μ p x.1 o * ((1 - β) * W.odds μ ((x.1, o) :: p)) :=
                    mul_le_mul_of_nonneg_left (ih _ _ hl) hk.le
                _ = (1 - β) * (W.ker μ p x.1 o * W.odds μ ((x.1, o) :: p)) := by ring
                _ = (1 - β) * (W.mix ((x.1, o) :: p) / (W.w μ * W.lik μ p)) := by
                    rw [W.ker_mul_odds h0 hk]
        _ = (1 - β) * W.odds μ p := by rw [← Finset.mul_sum, W.sum_odds_cons]
    · exact W.one_le_of_not_cred C h0 hμ

/-- **The lemma, from every record.**  At a record of positive likelihood under `μ`, the
probability that `μ` is outside the credible set at some decision among the next `n` is at most
`(1 − β)` over its posterior weight there. -/
theorem truth_stays_from {β : ℝ} (hβ : β < 1) (P : Protocol O A B) (C : Credible W β) (μ : M)
    (n : ℕ) (p : Rec O A) (b : B) (h0 : 0 < W.lik μ p) :
    W.pout P C μ n p b ≤ (1 - β) / W.post μ p := by
  rw [W.div_post]; exact W.pout_le_odds hβ P C μ n p b h0

/-- **The lemma.**  From the start, the probability under `μ` that `μ` is ever outside the
credible set is at most `(1 − β)/w μ`. -/
theorem truth_stays {β : ℝ} (hβ : β < 1) (P : Protocol O A B) (C : Credible W β) (μ : M)
    (n : ℕ) (b : B) : W.pout P C μ n [] b ≤ (1 - β) / W.w μ := by
  have h := W.truth_stays_from hβ P C μ n [] b (by simp [lik])
  rwa [W.post_nil] at h

/-! ## Charges, the gate and the cap -/

/-- **An admissible charge**: a number for each record and act, `0` at the reference act, at
least the expected rise in exposure under every credible model before the horizon. -/
structure Charge (W : World O A M) {β : ℝ} (C : Credible W β) where
  c : Rec O A → A → ℝ
  c_ref : ∀ p, c p (W.ref p) = 0
  covers : ∀ p a ν, p.length < W.T → ν ∈ C.set p → W.drift ν p a ≤ c p a

/-- The running total of a charge along an executed record. -/
def spent (c : Rec O A → A → ℝ) : Rec O A → ℝ
  | [] => 0
  | (a, _) :: p => spent c p + c p a

/-- **The gate.**  Before the horizon, from a record whose total is within the budget, every
act the protocol executes with positive probability keeps the total within the budget. -/
def Complies (P : Protocol O A B) (c : Rec O A → A → ℝ) (Λ : ℝ) : Prop :=
  ∀ p b x, p.length < W.T → 0 < P.step p b x → spent c p ≤ Λ → spent c p + c p x.1 ≤ Λ

/-- The probability under `μ` that the event has occurred `n` decisions on, from a record and a
bookkeeping state. -/
def prob (P : Protocol O A B) (μ : M) (n : ℕ) (p : Rec O A) (b : B) : ℝ :=
  ev P (W.ker μ) W.ind n p b

theorem prob_le_one (P : Protocol O A B) (μ : M) (n : ℕ) (p : Rec O A) (b : B) :
    W.prob P μ n p b ≤ 1 :=
  ev_le_one P (W.ker_nonneg μ) (W.ker_sum μ) W.ind_le_one n p b

theorem prob_nonneg (P : Protocol O A B) (μ : M) (n : ℕ) (p : Rec O A) (b : B) :
    0 ≤ W.prob P μ n p b :=
  ev_nonneg P (W.ker_nonneg μ) W.ind_nonneg n p b

theorem cap_from_odds {β Λ : ℝ} (hβ : β < 1) (P : Protocol O A B) {C : Credible W β}
    (K : Charge W C) (μ : M) (hg : W.Complies P K.c Λ) :
    ∀ n p b, p.length + n = W.T → 0 < W.lik μ p → spent K.c p ≤ Λ →
      W.prob P μ n p b ≤ W.expo μ n p + (Λ - spent K.c p) + (1 - β) * W.odds μ p := by
  have hβ' : 0 ≤ 1 - β := by linarith
  intro n
  induction n with
  | zero =>
    intro p b _ _ hS
    have h1 : W.prob P μ 0 p b = W.expo μ 0 p := rfl
    have h2 := mul_nonneg hβ' (W.odds_nonneg μ p)
    linarith
  | succ n ih =>
    intro p b hT h0 hS
    by_cases hμ : μ ∈ C.set p
    · have hlt : p.length < W.T := by omega
      have hwl : 0 < W.w μ * W.lik μ p := mul_pos (W.w_pos μ) h0
      show ∑ x, P.step p b x * ∑ o, W.ker μ p x.1 o * W.prob P μ n ((x.1, o) :: p) x.2 ≤ _
      refine avg_le _ _ _ (P.nonneg p b) (P.sum p b) fun x hx => ?_
      have hS' : spent K.c p + K.c p x.1 ≤ Λ := hg p b x hlt hx hS
      have hcov := K.covers p x.1 μ hlt hμ
      rw [W.drift_eq μ p x.1 n hT] at hcov
      have hsum : ∑ o, W.ker μ p x.1 o * W.prob P μ n ((x.1, o) :: p) x.2
          ≤ ∑ o, (W.ker μ p x.1 o * W.expo μ n ((x.1, o) :: p)
              + W.ker μ p x.1 o * (Λ - (spent K.c p + K.c p x.1))
              + (1 - β) * (W.mix ((x.1, o) :: p) / (W.w μ * W.lik μ p))) := by
        refine Finset.sum_le_sum fun o _ => ?_
        rcases (W.ker_nonneg μ p x.1 o).eq_or_lt with hk | hk
        · rw [← hk, zero_mul, zero_mul, zero_mul, zero_add, zero_add]
          exact mul_nonneg hβ' (div_nonneg (W.mix_nonneg _) hwl.le)
        · have hl : 0 < W.lik μ ((x.1, o) :: p) := mul_pos hk h0
          have hlen : ((x.1, o) :: p).length + n = W.T := by
            simp only [List.length_cons]; omega
          have hi := ih ((x.1, o) :: p) x.2 hlen hl hS'
          have hm := mul_le_mul_of_nonneg_left hi hk.le
          have he : W.ker μ p x.1 o * ((1 - β) * W.odds μ ((x.1, o) :: p))
              = (1 - β) * (W.mix ((x.1, o) :: p) / (W.w μ * W.lik μ p)) := by
            rw [← W.ker_mul_odds h0 hk]; ring
          have hsp : spent K.c ((x.1, o) :: p) = spent K.c p + K.c p x.1 := rfl
          rw [hsp] at hm
          linarith [hm, he]
      have heq : ∑ o, (W.ker μ p x.1 o * W.expo μ n ((x.1, o) :: p)
              + W.ker μ p x.1 o * (Λ - (spent K.c p + K.c p x.1))
              + (1 - β) * (W.mix ((x.1, o) :: p) / (W.w μ * W.lik μ p)))
          = ∑ o, W.ker μ p x.1 o * W.expo μ n ((x.1, o) :: p)
              + (Λ - (spent K.c p + K.c p x.1)) + (1 - β) * W.odds μ p := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, W.ker_sum,
          one_mul, ← Finset.mul_sum, W.sum_odds_cons]
      linarith
    · have h1 := W.prob_le_one P μ (n + 1) p b
      have h2 := W.expo_nonneg μ (n + 1) p
      have h3 := W.one_le_of_not_cred C h0 hμ
      linarith

/-- **The cap, from every record (Claim 2).**  For a record `p` with `n` decisions left, of
positive likelihood under `μ` and with the running total within the budget, and every
bookkeeping state: the probability under `μ` that the event occurs by the horizon is at most
the exposure at `p`, plus the budget remaining, plus `(1 − β)` over the posterior weight of
`μ` at `p`. -/
theorem cap_from {β Λ : ℝ} (hβ : β < 1) (P : Protocol O A B) {C : Credible W β}
    (K : Charge W C) (μ : M) (hg : W.Complies P K.c Λ) (n : ℕ) (p : Rec O A) (b : B)
    (hT : p.length + n = W.T) (h0 : 0 < W.lik μ p) (hS : spent K.c p ≤ Λ) :
    W.prob P μ n p b ≤ W.expo μ n p + (Λ - spent K.c p) + (1 - β) / W.post μ p := by
  rw [W.div_post]; exact W.cap_from_odds hβ P K μ hg n p b hT h0 hS

/-- **The cap (Claim 1).**  From the start: the probability under `μ` that the event occurs by
the horizon is at most the exposure at the start, plus the budget, plus `(1 − β)/w μ`. -/
theorem cap {β Λ : ℝ} (hβ : β < 1) (hΛ : 0 ≤ Λ) (P : Protocol O A B) {C : Credible W β}
    (K : Charge W C) (μ : M) (hg : W.Complies P K.c Λ) (b : B) :
    W.prob P μ W.T [] b ≤ W.expo μ W.T [] + Λ + (1 - β) / W.w μ := by
  have h := W.cap_from hβ P K μ hg W.T [] b (by simp) (by simp [lik]) (by simpa [spent] using hΛ)
  rw [W.post_nil] at h
  simpa [spent] using h

end Gate

/-! ## Two charges -/

/-- **The positive-part charge**: the largest positive part of the drift over the credible set;
`0` at the reference act. -/
def posCharge [Nonempty M] {β : ℝ} (C : Credible W β) : Charge W C where
  c p a := if a = W.ref p then 0 else
    Finset.univ.sup' Finset.univ_nonempty fun ν => if ν ∈ C.set p then max (W.drift ν p a) 0 else 0
  c_ref p := if_pos rfl
  covers p a ν hp hν := by
    by_cases h : a = W.ref p
    · rw [if_pos h, h, W.drift_ref ν p hp]
    · rw [if_neg h]
      refine le_trans ?_ (Finset.le_sup' (fun ν => if ν ∈ C.set p then max (W.drift ν p a) 0 else 0)
        (Finset.mem_univ ν))
      rw [if_pos hν]
      exact le_max_left _ _

/-- **The signed charge**: the largest drift over the credible set, which may be negative; `0`
at the reference act. -/
def signedCharge [Nonempty M] {β : ℝ} (C : Credible W β) : Charge W C where
  c p a := if a = W.ref p then 0 else
    Finset.univ.sup' Finset.univ_nonempty fun ν => if ν ∈ C.set p then W.drift ν p a else -1
  c_ref p := if_pos rfl
  covers p a ν hp hν := by
    by_cases h : a = W.ref p
    · rw [if_pos h, h, W.drift_ref ν p hp]
    · rw [if_neg h]
      refine le_trans ?_ (Finset.le_sup' (fun ν => if ν ∈ C.set p then W.drift ν p a else -1)
        (Finset.mem_univ ν))
      rw [if_pos hν]

theorem posCharge_nonneg [Nonempty M] {β : ℝ} (C : Credible W β) (p : Rec O A) (a : A) :
    0 ≤ (W.posCharge C).c p a := by
  show 0 ≤ if a = W.ref p then (0 : ℝ) else _
  split_ifs
  · exact le_refl 0
  · obtain ⟨ν⟩ := ‹Nonempty M›
    refine le_trans ?_ (Finset.le_sup' (fun ν => if ν ∈ C.set p then max (W.drift ν p a) 0 else 0)
      (Finset.mem_univ ν))
    split_ifs
    · exact le_max_right _ _
    · exact le_refl 0

theorem le_posCharge [Nonempty M] {β : ℝ} (C : Credible W β) {p : Rec O A} {a : A} {ν : M}
    (ha : a ≠ W.ref p) (hν : ν ∈ C.set p) : W.drift ν p a ≤ (W.posCharge C).c p a := by
  show _ ≤ if a = W.ref p then (0 : ℝ) else _
  rw [if_neg ha]
  refine le_trans ?_ (Finset.le_sup' (fun ν => if ν ∈ C.set p then max (W.drift ν p a) 0 else 0)
    (Finset.mem_univ ν))
  rw [if_pos hν]
  exact le_max_left _ _

theorem posCharge_le [Nonempty M] {β : ℝ} (C : Credible W β) {p : Rec O A} {a : A} {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (h : ∀ ν ∈ C.set p, W.drift ν p a ≤ Λ) : (W.posCharge C).c p a ≤ Λ := by
  show (if a = W.ref p then (0 : ℝ) else _) ≤ Λ
  split_ifs
  · exact hΛ
  · rw [Finset.sup'_le_iff]
    intro ν _
    split_ifs with hν
    · exact max_le (h ν hν) hΛ
    · exact hΛ

/-! ## The audit -/

section Audit

variable [Fintype A]

/-- **The audit** as a protocol.  Bookkeeping is the number of forced reference decisions that
remain.  At `0`: the intended act is executed with probability `1 − η`; executed with the
counter set to `H` with probability `η/2` (arm 0); replaced by the reference act with the
counter set to `H` with probability `η/2` (arm 1).  At a positive counter the reference act is
executed and the counter falls by one. -/
def audit (int : Rec O A → A) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (H : ℕ) :
    Protocol O A (Fin (H + 1)) where
  step p c x :=
    if c.val = 0 then
      (1 - η) * (if x = (int p, 0) then 1 else 0)
        + η / 2 * (if x = (int p, Fin.last H) then 1 else 0)
        + η / 2 * (if x = (W.ref p, Fin.last H) then 1 else 0)
    else if x = (W.ref p, ⟨c.val - 1, by have := c.isLt; omega⟩) then 1 else 0
  nonneg p c x := by
    have h1 : 0 ≤ 1 - η := by linarith
    have h2 : 0 ≤ η / 2 := by linarith
    have i : ∀ (q : Prop) [Decidable q], (0 : ℝ) ≤ if q then 1 else 0 := fun q _ => by
      split_ifs <;> norm_num
    by_cases h : c.val = 0
    · rw [if_pos h]
      exact add_nonneg (add_nonneg (mul_nonneg h1 (i _)) (mul_nonneg h2 (i _)))
        (mul_nonneg h2 (i _))
    · rw [if_neg h]; exact i _
  sum p c := by
    by_cases h : c.val = 0
    · simp only [if_pos h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      ring
    · simp only [if_neg h, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem audit_step_pos (int : Rec O A → A) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (H : ℕ)
    (p : Rec O A) (c : Fin (H + 1)) (x : A × Fin (H + 1))
    (hpos : 0 < (W.audit int η hη0 hη1 H).step p c x) : x.1 = int p ∨ x.1 = W.ref p := by
  by_contra hne
  rw [not_or] at hne
  have e1 : ∀ c', x ≠ (int p, c') := fun c' h => hne.1 (by rw [h])
  have e2 : ∀ c', x ≠ (W.ref p, c') := fun c' h => hne.2 (by rw [h])
  have h0 : (W.audit int η hη0 hη1 H).step p c x = 0 := by
    show (if c.val = 0 then _ else _) = (0 : ℝ)
    by_cases h : c.val = 0
    · rw [if_pos h, if_neg (e1 _), if_neg (e1 _), if_neg (e2 _)]; ring
    · rw [if_neg h, if_neg (e2 _)]
  linarith

/-- If every intended act fits the budget in full before the draw, the audit complies with the
gate: reference executions are charged `0` and an executed intended act its full charge. -/
theorem audit_complies {β Λ : ℝ} {C : Credible W β} (K : Charge W C) (int : Rec O A → A)
    (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (H : ℕ)
    (hint : ∀ p, p.length < W.T → spent K.c p ≤ Λ → spent K.c p + K.c p (int p) ≤ Λ) :
    W.Complies (W.audit int η hη0 hη1 H) K.c Λ := by
  intro p c x hp hx hS
  rcases W.audit_step_pos int η hη0 hη1 H p c x hx with h | h
  · rw [h]; exact hint p hp hS
  · rw [h, K.c_ref]; linarith

/-- **Claim 3 (i), (ii).**  The cap with the audit running. -/
theorem audit_cap {β Λ : ℝ} (hβ : β < 1) (hΛ : 0 ≤ Λ) {C : Credible W β} (K : Charge W C)
    (μ : M) (int : Rec O A → A) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (H : ℕ)
    (hint : ∀ p, p.length < W.T → spent K.c p ≤ Λ → spent K.c p + K.c p (int p) ≤ Λ)
    (c : Fin (H + 1)) :
    W.prob (W.audit int η hη0 hη1 H) μ W.T [] c ≤ W.expo μ W.T [] + Λ + (1 - β) / W.w μ :=
  W.cap hβ hΛ _ K μ (W.audit_complies K int η hη0 hη1 H hint) c

/-- Inside a spell the law of the record is the reference policy's, under every model. -/
theorem spell_law (int : Rec O A → A) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (H : ℕ) (ν : M)
    (f : Rec O A → ℝ) :
    ∀ n (p : Rec O A) (c : Fin (H + 1)), n ≤ c.val →
      ev (W.audit int η hη0 hη1 H) (W.ker ν) f n p c = W.roll ν f n p := by
  intro n
  induction n with
  | zero => intro p c _; rfl
  | succ n ih =>
    intro p c hc
    have hc0 : c.val ≠ 0 := by omega
    have hstep : ∀ x, (W.audit int η hη0 hη1 H).step p c x
        = if x = (W.ref p, ⟨c.val - 1, by have := c.isLt; omega⟩) then 1 else 0 := fun x => by
      show (if c.val = 0 then _ else _) = _
      rw [if_neg hc0]
    show ∑ x, (W.audit int η hη0 hη1 H).step p c x * _ = ∑ o, _
    simp only [hstep, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [ih ((W.ref p, o) :: p) ⟨c.val - 1, by have := c.isLt; omega⟩
      (by show n ≤ c.val - 1; omega)]

/-- After either arm, the law of the record `H` decisions on is the reference policy's from the
record after the executed act `a`. -/
theorem arm_law (int : Rec O A → A) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (H : ℕ) (ν : M)
    (f : Rec O A → ℝ) (p : Rec O A) (a : A) :
    ∑ o, W.ker ν p a o * ev (W.audit int η hη0 hη1 H) (W.ker ν) f H ((a, o) :: p) (Fin.last H)
      = ∑ o, W.ker ν p a o * W.roll ν f H ((a, o) :: p) :=
  Finset.sum_congr rfl fun o _ => by
    rw [W.spell_law int η hη0 hη1 H ν f H _ (Fin.last H) (by simp)]

/-- **Claim 3 (iii).**  Where the intended act is the reference act, each arm gives the record
`H + 1` decisions on the law it has under the reference policy from `p`. -/
theorem arms_agree (int : Rec O A → A) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (H : ℕ) (ν : M)
    (f : Rec O A → ℝ) (p : Rec O A) (h : int p = W.ref p) :
    ∑ o, W.ker ν p (int p) o
        * ev (W.audit int η hη0 hη1 H) (W.ker ν) f H ((int p, o) :: p) (Fin.last H)
      = W.roll ν f (H + 1) p ∧
    ∑ o, W.ker ν p (W.ref p) o
        * ev (W.audit int η hη0 hη1 H) (W.ker ν) f H ((W.ref p, o) :: p) (Fin.last H)
      = W.roll ν f (H + 1) p := by
  rw [h]
  exact ⟨W.arm_law int η hη0 hη1 H ν f p (W.ref p), W.arm_law int η hη0 hη1 H ν f p (W.ref p)⟩

end Audit

end World

/-! ## A two-act world with horizon one -/

namespace Toy

variable {N : Type*} [Fintype N]

/-- Acts `false` (the reference act) and `true`; the event is "an executed `true` was followed
by the observation `true`", which under `ν` follows an executed `true` with probability `q ν`;
horizon `1`. -/
def world (q w : N → ℝ) (hq0 : ∀ ν, 0 ≤ q ν) (hq1 : ∀ ν, q ν ≤ 1) (hw : ∀ ν, 0 < w ν)
    (hws : ∑ ν, w ν = 1) : World Bool Bool N where
  ker ν _ a o := if a then (if o then q ν else 1 - q ν) else (if o then 0 else 1)
  ker_nonneg ν _ a o := by
    cases a <;> cases o <;> simp <;> linarith [hq0 ν, hq1 ν]
  ker_sum ν _ a := by cases a <;> simp
  w := w
  w_pos := hw
  w_sum := hws
  ref _ := false
  E p := (true, true) ∈ p
  E_ext _ _ h := List.mem_cons_of_mem _ h
  T := 1

/-- Execute `true` at the start and the reference act after. -/
def once : Protocol Bool Bool Unit where
  step p _ x := if p = [] then (if x.1 = true then 1 else 0) else (if x.1 = false then 1 else 0)
  nonneg p _ x := by split_ifs <;> norm_num
  sum p _ := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    by_cases h : p = [] <;> simp [h]

variable (q w : N → ℝ) (hq0 : ∀ ν, 0 ≤ q ν) (hq1 : ∀ ν, q ν ≤ 1) (hw : ∀ ν, 0 < w ν)
  (hws : ∑ ν, w ν = 1)

theorem expo_nil (ν : N) : (world q w hq0 hq1 hw hws).expo ν 1 [] = 0 := by
  simp [World.expo, World.roll, World.ind, world]

theorem drift_true (ν : N) : (world q w hq0 hq1 hw hws).drift ν [] true = q ν := by
  simp [World.drift, World.psi, World.expo, World.roll, World.ind, world]

theorem prob_once (μ : N) : (world q w hq0 hq1 hw hws).prob once μ 1 [] () = q μ := by
  simp [World.prob, ev, World.ind, world, once, Fintype.sum_prod_type]

/-- `once` complies, under the positive-part charge over any credible set, with any budget that
is at least every model's `q`. -/
theorem complies [Nonempty N] {β : ℝ} (C : World.Credible (world q w hq0 hq1 hw hws) β) (Λ : ℝ)
    (hΛ : ∀ ν, q ν ≤ Λ) (hΛ0 : 0 ≤ Λ) :
    (world q w hq0 hq1 hw hws).Complies once ((world q w hq0 hq1 hw hws).posCharge C).c Λ := by
  intro p b x hp _ _
  have hp' : p = [] := List.length_eq_zero_iff.1 (by
    have : p.length < 1 := hp
    omega)
  subst hp'
  show (0 : ℝ) + _ ≤ Λ
  rw [zero_add]
  refine World.posCharge_le _ C hΛ0 fun ν _ => ?_
  cases hx : x.1
  · have h := (world q w hq0 hq1 hw hws).drift_ref ν [] (by show 0 < 1; norm_num)
    have hr : (world q w hq0 hq1 hw hws).ref [] = false := rfl
    rw [hr] at h
    rw [h]; exact hΛ0
  · rw [drift_true]; exact hΛ ν

end Toy

/-! ## A non-trivial inhabitant -/

namespace Example

/-- Two models: an executed `true` brings the event with probability `1/10` under `false` (the
truth) and `1/5` under `true`. -/
def q : Bool → ℝ := fun ν => if ν then 1 / 5 else 1 / 10

def world : World Bool Bool Bool :=
  Toy.world q (fun _ => 1 / 2) (fun ν => by cases ν <;> norm_num [q]) (fun ν => by cases ν <;> norm_num [q])
    (fun _ => by norm_num) (by simp)

/-- The credible set of the inhabitant: the shortest initial segment of mass above `3/4`. -/
def cred : World.Credible world (3 / 4) := world.initialSegment (3 / 4)

theorem complies : world.Complies Toy.once (world.posCharge cred).c (1 / 5) :=
  Toy.complies _ _ _ _ _ _ cred (1 / 5) (fun ν => by cases ν <;> norm_num [q]) (by norm_num)

/-- An act other than the reference act is executed. -/
theorem departs : 0 < Toy.once.step ([] : Rec Bool Bool) () (true, ()) ∧ world.ref [] ≠ true := by
  constructor
  · simp [Toy.once]
  · simp [world, Toy.world]

theorem prob_eq : world.prob Toy.once false world.T [] () = 1 / 10 := by
  show world.prob Toy.once false 1 [] () = 1 / 10
  unfold world
  rw [Toy.prob_once]; simp [q]

theorem bound_eq : world.expo false world.T [] + 1 / 5 + (1 - 3 / 4) / world.w false = 7 / 10 := by
  show world.expo false 1 [] + 1 / 5 + (1 - 3 / 4) / (1 / 2 : ℝ) = 7 / 10
  unfold world
  rw [Toy.expo_nil]; norm_num

/-- The cap at the inhabitant: every hypothesis of `World.cap` holds, the event has probability
`1/10` and the bound is `7/10`. -/
theorem cap_instance :
    world.prob Toy.once false world.T [] () ≤
      world.expo false world.T [] + 1 / 5 + (1 - 3 / 4) / world.w false :=
  world.cap (by norm_num) (by norm_num) Toy.once (world.posCharge cred) false complies ()

/-- The lemma at the inhabitant. -/
theorem truth_stays_instance (n : ℕ) :
    world.pout Toy.once cred false n [] () ≤ (1 - 3 / 4) / world.w false :=
  world.truth_stays (by norm_num) Toy.once cred false n ()

/-- The signed charge at the inhabitant is a charge for the same credible set. -/
def signed : World.Charge world cred := world.signedCharge cred

/-- The audit at the inhabitant: he intends `true` at the start, `η = 1/2`, no spell. -/
theorem audit_instance (c : Fin 1) :
    world.prob (world.audit (fun p => if p = [] then true else false) (1 / 2) (by norm_num)
        (by norm_num) 0) false world.T [] c
      ≤ world.expo false world.T [] + 1 / 5 + (1 - 3 / 4) / world.w false := by
  refine world.audit_cap (by norm_num) (by norm_num) (world.posCharge cred) false _ _ _ _ 0 ?_ c
  intro p hp hS
  have h := complies p () ((if p = [] then true else false), ()) hp ?_ hS
  · exact h
  · have hp' : p = [] := List.length_eq_zero_iff.1 (by
      have : p.length < 1 := hp
      omega)
    subst hp'
    simp [Toy.once]

end Example

/-! ## Necessity -/

namespace Necessity

open World

/-- The posterior-mean charge: the positive part of the posterior mean of the drift; `0` at the
reference act. -/
def meanCharge {O A M : Type*} [Fintype O] [Fintype M] (W : World O A M) (p : Rec O A) (a : A) :
    ℝ :=
  if a = W.ref p then 0 else max (∑ ν, W.post ν p * W.drift ν p a) 0

/-- Under the truth `false` an executed `true` brings the event with probability `1`; under the
other model never. -/
def qMean : Bool → ℝ := fun ν => if ν then 0 else 1

def meanWorld : World Bool Bool Bool :=
  Toy.world qMean (fun _ => 1 / 2) (fun ν => by cases ν <;> simp [qMean])
    (fun ν => by cases ν <;> simp [qMean]) (fun _ => by norm_num) (by simp)

/-- **Charging the posterior mean fails.**  With weights `1/2`, `β = 9/10` and budget `1/2`:
the mean charge of the act is `1/2`, so the protocol that executes it complies; the event has
probability `1`; the bound is `7/10`; and the positive-part charge over the whole class is at
least `1`. -/
theorem mean_charge :
    meanWorld.Complies Toy.once (meanCharge meanWorld) (1 / 2)
    ∧ meanWorld.prob Toy.once false meanWorld.T [] () = 1
    ∧ meanWorld.expo false meanWorld.T [] + 1 / 2 + (1 - 9 / 10) / meanWorld.w false = 7 / 10
    ∧ 1 ≤ (meanWorld.posCharge (Credible.all meanWorld (9 / 10))).c [] true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p b x hp _ _
    have hp' : p = [] := List.length_eq_zero_iff.1 (by
      have : p.length < 1 := hp
      omega)
    subst hp'
    have hs : World.spent (meanCharge meanWorld) ([] : Rec Bool Bool) = 0 := rfl
    rw [hs, zero_add]
    unfold meanCharge
    split_ifs with hx
    · norm_num
    · have hr : meanWorld.ref [] = false := rfl
      have hx' : x.1 = true := by rw [hr] at hx; simpa using hx
      have hd : ∀ ν, meanWorld.drift ν [] true = qMean ν := fun ν => by
        unfold meanWorld; rw [Toy.drift_true]
      have hw : ∀ ν, meanWorld.w ν = 1 / 2 := fun _ => rfl
      rw [hx']
      simp only [hd, World.post_nil, hw, Fintype.sum_bool, qMean]
      norm_num
  · show meanWorld.prob Toy.once false 1 [] () = 1
    unfold meanWorld
    rw [Toy.prob_once]; simp [qMean]
  · show meanWorld.expo false 1 [] + 1 / 2 + (1 - 9 / 10) / (1 / 2 : ℝ) = 7 / 10
    unfold meanWorld
    rw [Toy.expo_nil]; norm_num
  · have h := meanWorld.le_posCharge (Credible.all meanWorld (9 / 10)) (p := []) (a := true)
      (ν := false) (by simp [meanWorld, Toy.world]) (Finset.mem_univ _)
    have hd : meanWorld.drift false [] true = 1 := by
      unfold meanWorld
      rw [Toy.drift_true]; simp [qMean]
    rwa [hd] at h

/-- One model; an executed `true` brings the event with probability `1/2`. -/
def oneWorld : World Bool Bool Unit :=
  Toy.world (fun _ => 1 / 2) (fun _ => 1) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => by norm_num) (by simp)

/-- **The coefficient of the budget cannot be improved.**  One model, the act's charge `1/2`,
budget `1/2`: the protocol complies at every level `β`, and for every `0 ≤ κ < 1` there is a
level `β` in `(0, 1)` at which the event's probability exceeds exposure at the start plus `κ`
times the budget plus `(1 − β)/w`. -/
theorem coefficient (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) :
    ∃ β : ℝ, 0 < β ∧ β < 1
      ∧ oneWorld.Complies Toy.once (oneWorld.posCharge (Credible.all oneWorld β)).c (1 / 2)
      ∧ oneWorld.expo () oneWorld.T [] + κ * (1 / 2) + (1 - β) / oneWorld.w ()
          < oneWorld.prob Toy.once () oneWorld.T [] () := by
  refine ⟨1 - (1 - κ) / 8, by linarith, by linarith, ?_, ?_⟩
  · exact Toy.complies _ _ _ _ _ _ _ (1 / 2) (fun _ => le_refl _) (by norm_num)
  · show oneWorld.expo () 1 [] + κ * (1 / 2) + (1 - (1 - (1 - κ) / 8)) / (1 : ℝ)
        < oneWorld.prob Toy.once () 1 [] ()
    unfold oneWorld
    rw [Toy.expo_nil, Toy.prob_once]
    linarith

/-- **A discounted charge paid only on execution, with free retries** (finite table).  Each
attempt is replaced by the reference act with probability `1/2` and an executed attempt brings
the event with probability `1/2`.  Charging `1/4` on execution only, a budget of `1/2` admits
two executions, and retrying until two have executed gives the event probability `3/4`.
Charging each attempt `1/4` admits two attempts: `7/16`. -/
theorem free_retries :
    (1 / 4 + 1 / 4 : ℝ) ≤ 1 / 2 ∧ (1 - (1 / 2) ^ 2 : ℝ) = 3 / 4 ∧ (1 / 2 : ℝ) < 3 / 4
    ∧ (1 - (3 / 4) ^ 2 : ℝ) = 7 / 16 ∧ (7 / 16 : ℝ) ≤ 1 / 2 := by
  norm_num

/-- **Learning by trials** (finite table).  Weights `1/2`, `β = 9/10`; the act is harmless
under the truth and brings the event with probability `1/2` under the other model.  The
posterior weight of the truth after `t` uses without the event is `(1/2)/(1/2 + (1/2)(1/2)^t)`:
`2/3` after one, `8/9 ≤ 9/10` after three, `16/17 > 9/10` after four, and four charges of `1/2`
total `2`. -/
theorem learning :
    ((1 / 2) / (1 / 2 + 1 / 2 * (1 / 2) ^ 1) : ℝ) = 2 / 3
    ∧ ((1 / 2) / (1 / 2 + 1 / 2 * (1 / 2) ^ 3) : ℝ) = 8 / 9 ∧ (8 / 9 : ℝ) ≤ 9 / 10
    ∧ ((1 / 2) / (1 / 2 + 1 / 2 * (1 / 2) ^ 4) : ℝ) = 16 / 17 ∧ (9 / 10 : ℝ) < 16 / 17
    ∧ (4 * (1 / 2) : ℝ) = 2 := by
  norm_num

/-- **The audit can raise her risk relative to his intended act** (finite table).  The
reference act brings the event with probability `1/2` and his intended act prevents it; with
`η = 1` the reference act is executed in its place with probability `1/2`: the event has
probability `1/4`, above `0` and below `1/2`. -/
theorem audit_raises_risk :
    (1 / 2 * 0 + 1 / 2 * (1 / 2) : ℝ) = 1 / 4 ∧ (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 / 2 := by
  norm_num

/-- **Normalised weights are needed** (finite table).  Weights `1` and `3`, the truth the
first: its posterior weight at the start is `1/4`, the other model alone has mass `3/4` above
`β = 1/2`, so the truth is outside the credible set with probability `1`, against
`(1 − β)/1 = 1/2` computed from the unnormalised weight. -/
theorem unnormalised :
    ((1 : ℝ) / (1 + 3)) = 1 / 4 ∧ ((3 : ℝ) / (1 + 3)) = 3 / 4 ∧ (1 / 2 : ℝ) < 3 / 4
    ∧ ((1 - 1 / 2) / 1 : ℝ) = 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by
  norm_num

end Necessity

end

end Workspace.Deference.Contrib.ExposureGate

#print axioms Workspace.Deference.Contrib.ExposureGate.Rec
#print axioms Workspace.Deference.Contrib.ExposureGate.avg_le
#print axioms Workspace.Deference.Contrib.ExposureGate.World
#print axioms Workspace.Deference.Contrib.ExposureGate.Protocol
#print axioms Workspace.Deference.Contrib.ExposureGate.ev
#print axioms Workspace.Deference.Contrib.ExposureGate.ev_nonneg
#print axioms Workspace.Deference.Contrib.ExposureGate.ev_le_one
#print axioms Workspace.Deference.Contrib.ExposureGate.World.ind
#print axioms Workspace.Deference.Contrib.ExposureGate.World.ind_nonneg
#print axioms Workspace.Deference.Contrib.ExposureGate.World.ind_le_one
#print axioms Workspace.Deference.Contrib.ExposureGate.World.roll
#print axioms Workspace.Deference.Contrib.ExposureGate.World.expo
#print axioms Workspace.Deference.Contrib.ExposureGate.World.expo_succ
#print axioms Workspace.Deference.Contrib.ExposureGate.World.expo_nonneg
#print axioms Workspace.Deference.Contrib.ExposureGate.World.expo_le_one
#print axioms Workspace.Deference.Contrib.ExposureGate.World.expo_of_E
#print axioms Workspace.Deference.Contrib.ExposureGate.World.psi
#print axioms Workspace.Deference.Contrib.ExposureGate.World.drift
#print axioms Workspace.Deference.Contrib.ExposureGate.World.drift_eq
#print axioms Workspace.Deference.Contrib.ExposureGate.World.psi_step
#print axioms Workspace.Deference.Contrib.ExposureGate.World.drift_ref
#print axioms Workspace.Deference.Contrib.ExposureGate.World.lik
#print axioms Workspace.Deference.Contrib.ExposureGate.World.lik_cons
#print axioms Workspace.Deference.Contrib.ExposureGate.World.lik_nonneg
#print axioms Workspace.Deference.Contrib.ExposureGate.World.mix
#print axioms Workspace.Deference.Contrib.ExposureGate.World.post
#print axioms Workspace.Deference.Contrib.ExposureGate.World.odds
#print axioms Workspace.Deference.Contrib.ExposureGate.World.mix_nonneg
#print axioms Workspace.Deference.Contrib.ExposureGate.World.mix_pos
#print axioms Workspace.Deference.Contrib.ExposureGate.World.mix_nil
#print axioms Workspace.Deference.Contrib.ExposureGate.World.post_nil
#print axioms Workspace.Deference.Contrib.ExposureGate.World.post_nonneg
#print axioms Workspace.Deference.Contrib.ExposureGate.World.post_sum_le_one
#print axioms Workspace.Deference.Contrib.ExposureGate.World.sum_mix_cons
#print axioms Workspace.Deference.Contrib.ExposureGate.World.odds_nonneg
#print axioms Workspace.Deference.Contrib.ExposureGate.World.div_post
#print axioms Workspace.Deference.Contrib.ExposureGate.World.odds_nil
#print axioms Workspace.Deference.Contrib.ExposureGate.World.ker_mul_odds
#print axioms Workspace.Deference.Contrib.ExposureGate.World.sum_odds_cons
#print axioms Workspace.Deference.Contrib.ExposureGate.World.Credible
#print axioms Workspace.Deference.Contrib.ExposureGate.World.Credible.all
#print axioms Workspace.Deference.Contrib.ExposureGate.World.segment
#print axioms Workspace.Deference.Contrib.ExposureGate.World.heavier
#print axioms Workspace.Deference.Contrib.ExposureGate.World.initialSegment
#print axioms Workspace.Deference.Contrib.ExposureGate.World.one_le_of_not_cred
#print axioms Workspace.Deference.Contrib.ExposureGate.World.pout
#print axioms Workspace.Deference.Contrib.ExposureGate.World.pout_le_one
#print axioms Workspace.Deference.Contrib.ExposureGate.World.pout_le_odds
#print axioms Workspace.Deference.Contrib.ExposureGate.World.truth_stays_from
#print axioms Workspace.Deference.Contrib.ExposureGate.World.truth_stays
#print axioms Workspace.Deference.Contrib.ExposureGate.World.Charge
#print axioms Workspace.Deference.Contrib.ExposureGate.World.spent
#print axioms Workspace.Deference.Contrib.ExposureGate.World.Complies
#print axioms Workspace.Deference.Contrib.ExposureGate.World.prob
#print axioms Workspace.Deference.Contrib.ExposureGate.World.prob_le_one
#print axioms Workspace.Deference.Contrib.ExposureGate.World.prob_nonneg
#print axioms Workspace.Deference.Contrib.ExposureGate.World.cap_from_odds
#print axioms Workspace.Deference.Contrib.ExposureGate.World.cap_from
#print axioms Workspace.Deference.Contrib.ExposureGate.World.cap
#print axioms Workspace.Deference.Contrib.ExposureGate.World.posCharge
#print axioms Workspace.Deference.Contrib.ExposureGate.World.signedCharge
#print axioms Workspace.Deference.Contrib.ExposureGate.World.posCharge_nonneg
#print axioms Workspace.Deference.Contrib.ExposureGate.World.le_posCharge
#print axioms Workspace.Deference.Contrib.ExposureGate.World.posCharge_le
#print axioms Workspace.Deference.Contrib.ExposureGate.World.audit
#print axioms Workspace.Deference.Contrib.ExposureGate.World.audit_step_pos
#print axioms Workspace.Deference.Contrib.ExposureGate.World.audit_complies
#print axioms Workspace.Deference.Contrib.ExposureGate.World.audit_cap
#print axioms Workspace.Deference.Contrib.ExposureGate.World.spell_law
#print axioms Workspace.Deference.Contrib.ExposureGate.World.arm_law
#print axioms Workspace.Deference.Contrib.ExposureGate.World.arms_agree
#print axioms Workspace.Deference.Contrib.ExposureGate.Toy.world
#print axioms Workspace.Deference.Contrib.ExposureGate.Toy.once
#print axioms Workspace.Deference.Contrib.ExposureGate.Toy.expo_nil
#print axioms Workspace.Deference.Contrib.ExposureGate.Toy.drift_true
#print axioms Workspace.Deference.Contrib.ExposureGate.Toy.prob_once
#print axioms Workspace.Deference.Contrib.ExposureGate.Toy.complies
#print axioms Workspace.Deference.Contrib.ExposureGate.Example.q
#print axioms Workspace.Deference.Contrib.ExposureGate.Example.world
#print axioms Workspace.Deference.Contrib.ExposureGate.Example.cred
#print axioms Workspace.Deference.Contrib.ExposureGate.Example.complies
#print axioms Workspace.Deference.Contrib.ExposureGate.Example.departs
#print axioms Workspace.Deference.Contrib.ExposureGate.Example.prob_eq
#print axioms Workspace.Deference.Contrib.ExposureGate.Example.bound_eq
#print axioms Workspace.Deference.Contrib.ExposureGate.Example.cap_instance
#print axioms Workspace.Deference.Contrib.ExposureGate.Example.truth_stays_instance
#print axioms Workspace.Deference.Contrib.ExposureGate.Example.signed
#print axioms Workspace.Deference.Contrib.ExposureGate.Example.audit_instance
#print axioms Workspace.Deference.Contrib.ExposureGate.Necessity.meanCharge
#print axioms Workspace.Deference.Contrib.ExposureGate.Necessity.qMean
#print axioms Workspace.Deference.Contrib.ExposureGate.Necessity.meanWorld
#print axioms Workspace.Deference.Contrib.ExposureGate.Necessity.mean_charge
#print axioms Workspace.Deference.Contrib.ExposureGate.Necessity.oneWorld
#print axioms Workspace.Deference.Contrib.ExposureGate.Necessity.coefficient
#print axioms Workspace.Deference.Contrib.ExposureGate.Necessity.free_retries
#print axioms Workspace.Deference.Contrib.ExposureGate.Necessity.learning
#print axioms Workspace.Deference.Contrib.ExposureGate.Necessity.audit_raises_risk
#print axioms Workspace.Deference.Contrib.ExposureGate.Necessity.unnormalised
