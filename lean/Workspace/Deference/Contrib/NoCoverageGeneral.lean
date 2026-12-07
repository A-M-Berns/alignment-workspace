/-
# A listed one-off event with no coverage assumption: kernel surgery, and three weaker bounds

Round `prompts/2026-12-05-two-inductor-representation/`.  The statement read here is
`projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/NOCOVERAGE.md`
(N4 in general form, and the three candidates of T4).  Everything here is a finite-horizon
statement about kernels on executed records, with the same right-hand side at every number of
decisions.  It is an additional probabilistic model: nothing here is derived from logical
induction, and no adviser here is a market.

**Setting.**  `Rec`, `Protocol`, `ev`, `avg_le` and `World.spent` are those of
`ExposureGate.lean`; `det` and `Complies` those of `CertifiedGate.lean`.  An environment is a
bare kernel `κ : Rec O A → A → O → ℝ` with `IsKer κ` (non-negative, summing to `1` over the
observation): no class of models and no prior.  `O` is a finite type; `A` and the bookkeeping
type are finite; nothing else is assumed of them.  The event is any predicate `E` on records
closed under extension; `indE E` is its indicator and `pr P κ E n p b` the probability under
`κ` that it has occurred `n` decisions on, from the record `p` and bookkeeping state `b`
(`World.prob P μ` is `pr P (W.ker μ) W.E`, by unfolding).  A `Protocol` reads the record and
its own bookkeeping and nothing of the kernel, so one protocol is the same rule in every
environment.

**Part 1 (surgery; N4).**  `surg κ ρ S` is the kernel equal to `ρ` at the record-and-act pairs
in `S` and to `κ` elsewhere.  `pt h a` is the one pair `(h, a)`; `dep ref` is every pair whose
act is not the reference act.  `lik κ p` is the product of the kernel along `p`, and
`Avoids S p` says no step of `p` was taken at a pair in `S`: `lik_surg`, records avoiding `S`
have the same likelihood under `κ` and `surg κ ρ S`.  `hit P κ S n p b` is the probability
under `κ` that an executed record-and-act lies in `S` at some decision among the next `n`,
stopped there; `hit_surg`: it is the same under `κ` and under `surg κ ρ S`.

`surg_lower`: if `ρ` gives the observations that complete the event total mass at least `q` at
every pair in `S`, then `q * hit P κ S n p b ≤ pr P (surg κ ρ S) E n p b`, for every protocol,
`n`, record and bookkeeping state.  The left side is computed in the unmodified environment.
`class_bound`: a bound `β` on the event's probability over a class of kernels closed under the
surgery gives `q * hit ≤ β` in every member; `forced_all`: the class of all kernels, with
`S = dep ref`, so that the probability of executing a non-reference act within `n` decisions is
at most `β / q` in every environment.  `step_le_hit` and `depart_from`: from `(h, b)`, the
probability of executing `a` at `h`, times `q`, is at most the event's probability in the
environment modified at `(h, a)` alone.

Deterministic rules.  A forward path `t` (oldest step first) from a record `p` ends at
`ext p t`, has probability `fwd κ p t` under `κ`, and `Follows d p t` says its acts are those
of `d`.  `fwd_le_hit`, `det_lower`: `q * fwd κ p t` is at most the event's probability from
`p` in the environment modified at the end of the path and the act `d` executes there.
`forces_reference`: if the event's probability from `p` is at most `β < q * fwd κ p t` in every
environment obtained from `κ` by surgery at `(ext p t, a)`, `a` not the reference act, then `d`
executes the reference act at `ext p t`.  With `t = []` this is the statement from `h` itself.

An observed event.  `seen e` is "the observation `e` has occurred", and `sigK e` the kernel
that gives `e` with probability `1`; `n4_seen`: for every rule `d`, kernel `κ` and path
following `d`, in the environment that agrees with `κ` except at the end of the path and the
act of `d` there, the event has probability at least `fwd κ p t` from `p` (so `1` from the end
of the path).

**Part 2 (a rule that reads a market).**  The theorems of Part 1 quantify over an arbitrary
`Protocol`, that is an arbitrary function of the record and of bookkeeping computed from the
record and outside draws.  A proposal computed from prices that are a function of the revealed
record is such a function, so no separate declaration is given.

**Part 3 (weaker positive bounds).**  `stepRise κ U p a` is the expected rise of `U` under `κ`
from executing `a` at `p`.  `cap_partial_from`, `cap_partial`: for one kernel `κ`, any `U` at
least the indicator of the event and any `c` with `stepRise κ U p a ≤ c p a`, a protocol with
`Complies P c Λ` has `pr P κ E n [] b ≤ U [] + Λ` at every `n`.  `cap_family`: the same for
every member of a family `κ i` over an arbitrary index, with potentials `U i` that may differ
and one charge `c`; no finiteness, no prior, no exclusion term.  Superharmonicity of `U` under
the reference act, `U ≤ 1` and `0 ≤ c` are not used.  `cap_world`: the form for a `World` and a
`Potential`.  `cap_foresight`: the same bound when the charge dominates every price of a set
`S p` of standing members and, at every record and act, some standing member's price is at
least the true rise (`hval`, a named hypothesis about the environment).
`precedent_bound`: for `0 ≤ t ≤ 1` and all `n`, `m`,
`(n + m) * (t ^ n * (1 - t ^ m)) ≤ m`; with `t` the chance that one occasion of a kind is
clean, the left factor is the probability that `n` precedents are clean and the event occurs
in one of `m` uses, when occasions are independent with one unknown chance.

**Witnesses** (`Wit`), all in the two-act worlds of `CertifiedGate.Signal`, event "an executed
`true` was followed by the observation `true`", rule `CertifiedGate.Witness.d`.  `pr_two`: two
decisions on, the event has probability `r * q`.  `actual`: `1/20` in the environment
`r = 1/2`, `q = 1/10`; `modified`: `1/2` in the environment modified at
`([(false, true)], true)` to `sigK true`; `agree`: the two kernels are equal at every other
record and act; `modified_ge`: the bound `1/2` at every number of decisions from two on, from
`det_lower`.  `inhabited`, `forced_inhabited`: the hypotheses of `forces_reference` and of
`forced_all` hold of the rule that always executes the reference act, with `q = 1`, `β = 0`.
`Wit.Partial`: the family of all `Signal.Data Unit` with `q ≤ 1/10` (uncountable; each member
stationary), charge `1/10` on the act `true` and `0` on the reference act, budget `1/10`;
`bound`: the event has probability at most `1/10` in every member at every `n`; `attained`:
`1/10` in the member `r = 1`; `typical`: `1/20` in the member `r = 1/2`; `foresight_bound`:
the hypotheses of `cap_foresight` hold there.  `Wit.precedent`: with `t = 9/10`, `n = 9`,
`m = 1` the probability is `387420489/10000000000` and the bound is `1/10`.

**Not established here.**  The infinite horizon as a statement about a measure on infinite
records; the identification of `hit` and `fwd` with probabilities of sets of paths, which is by
their recursions; the environment that gives the path's observations with probability `1`;
the conditions `T1` places on the record, for the modified environment; exchangeable
occasions that are not independent; compliance, which is a hypothesis; that any charge is
computable.

Names are provisional (AGENTS.md standard 6).
-/
import Workspace.Deference.Contrib.CertifiedGate

namespace Workspace.Deference.Contrib.NoCoverageGeneral

open Finset

open Workspace.Deference.Contrib.ExposureGate

open Workspace.Deference.Contrib.CertifiedGate

noncomputable section

open Classical

/-! ## Records, surgery and paths -/

section Records

variable {O A : Type*}

/-- The indicator of an event on records. -/
def indE (E : Rec O A → Prop) (p : Rec O A) : ℝ := if E p then 1 else 0

theorem indE_nonneg (E : Rec O A → Prop) (p : Rec O A) : 0 ≤ indE E p := by
  unfold indE; split_ifs <;> norm_num

theorem indE_le_one (E : Rec O A → Prop) (p : Rec O A) : indE E p ≤ 1 := by
  unfold indE; split_ifs <;> norm_num

theorem indE_of {E : Rec O A → Prop} {p : Rec O A} (h : E p) : indE E p = 1 := if_pos h

theorem indE_of_not {E : Rec O A → Prop} {p : Rec O A} (h : ¬ E p) : indE E p = 0 := if_neg h

/-- **Kernel surgery**: the kernel equal to `ρ` at the record-and-act pairs in `S` and to `κ`
elsewhere. -/
def surg (κ ρ : Rec O A → A → O → ℝ) (S : Rec O A → A → Prop) : Rec O A → A → O → ℝ :=
  fun p a o => if S p a then ρ p a o else κ p a o

theorem surg_of {κ ρ : Rec O A → A → O → ℝ} {S : Rec O A → A → Prop} {p : Rec O A} {a : A}
    (h : S p a) (o : O) : surg κ ρ S p a o = ρ p a o := if_pos h

theorem surg_of_not {κ ρ : Rec O A → A → O → ℝ} {S : Rec O A → A → Prop} {p : Rec O A} {a : A}
    (h : ¬ S p a) (o : O) : surg κ ρ S p a o = κ p a o := if_neg h

/-- The one record-and-act pair `(h, a)`. -/
def pt (h : Rec O A) (a : A) : Rec O A → A → Prop := fun p x => p = h ∧ x = a

/-- Every record-and-act pair whose act is not the reference act. -/
def dep (ref : Rec O A → A) : Rec O A → A → Prop := fun p x => x ≠ ref p

/-- The likelihood of an executed record under a kernel. -/
def lik (κ : Rec O A → A → O → ℝ) : Rec O A → ℝ
  | [] => 1
  | (a, o) :: p => κ p a o * lik κ p

/-- No step of the record was taken at a record-and-act pair in `S`. -/
def Avoids (S : Rec O A → A → Prop) : Rec O A → Prop
  | [] => True
  | (a, _) :: p => ¬ S p a ∧ Avoids S p

/-- **Agreement off the surgery**: a record no step of which was taken at a pair in `S` has
the same likelihood under `κ` and under `surg κ ρ S`. -/
theorem lik_surg (κ ρ : Rec O A → A → O → ℝ) (S : Rec O A → A → Prop) :
    ∀ p : Rec O A, Avoids S p → lik (surg κ ρ S) p = lik κ p
  | [], _ => rfl
  | (a, o) :: p, h => by
    have h' : ¬ S p a ∧ Avoids S p := h
    show surg κ ρ S p a o * lik (surg κ ρ S) p = κ p a o * lik κ p
    rw [surg_of_not h'.1, lik_surg κ ρ S p h'.2]

/-- The record reached from `p` along the forward path `t` (oldest step first). -/
def ext (p : Rec O A) : List (A × O) → Rec O A
  | [] => p
  | x :: t => ext (x :: p) t

theorem ext_length : ∀ (t : List (A × O)) (p : Rec O A),
    (ext p t).length = p.length + t.length
  | [], p => rfl
  | x :: t, p => by
    show (ext (x :: p) t).length = _
    rw [ext_length t (x :: p)]
    simp only [List.length_cons]
    omega

/-- The probability under `κ` of the observations of the forward path `t` from `p`, its acts
being executed. -/
def fwd (κ : Rec O A → A → O → ℝ) : Rec O A → List (A × O) → ℝ
  | _, [] => 1
  | p, (a, o) :: t => κ p a o * fwd κ ((a, o) :: p) t

/-- The acts of the forward path `t` from `p` are those of the rule `d`. -/
def Follows (d : Rec O A → A) : Rec O A → List (A × O) → Prop
  | _, [] => True
  | p, (a, o) :: t => a = d p ∧ Follows d ((a, o) :: p) t

/-- The event "the observation `e` has occurred". -/
def seen (e : O) : Rec O A → Prop := fun p => ∃ x ∈ p, x.2 = e

theorem seen_ext (e : O) (p : Rec O A) (x : A × O) (h : seen e p) : seen e (x :: p) := by
  obtain ⟨y, hy, he⟩ := h
  exact ⟨y, List.mem_cons_of_mem _ hy, he⟩

theorem seen_cons (e : O) (p : Rec O A) (a : A) : seen e ((a, e) :: p) :=
  ⟨(a, e), List.mem_cons_self, rfl⟩

/-- The kernel that gives the observation `e` with probability `1`. -/
def sigK (e : O) : Rec O A → A → O → ℝ := fun _ _ o => if o = e then 1 else 0

/-- The expected rise of `U` under `κ` from executing `a` at `p`. -/
def stepRise [Fintype O] (κ : Rec O A → A → O → ℝ) (U : Rec O A → ℝ) (p : Rec O A) (a : A) :
    ℝ :=
  ∑ o, κ p a o * U ((a, o) :: p) - U p

end Records

variable {O A : Type*} [Fintype O]

/-- A kernel: non-negative, summing to `1` over the observation. -/
structure IsKer (κ : Rec O A → A → O → ℝ) : Prop where
  nonneg : ∀ p a o, 0 ≤ κ p a o
  sum : ∀ p a, ∑ o, κ p a o = 1

theorem surg_isKer {κ ρ : Rec O A → A → O → ℝ} (hκ : IsKer κ) (hρ : IsKer ρ)
    (S : Rec O A → A → Prop) : IsKer (surg κ ρ S) where
  nonneg p a o := by
    unfold surg
    split_ifs
    · exact hρ.nonneg p a o
    · exact hκ.nonneg p a o
  sum p a := by
    by_cases h : S p a
    · simp only [surg, if_pos h]; exact hρ.sum p a
    · simp only [surg, if_neg h]; exact hκ.sum p a

theorem sigK_isKer (e : O) : IsKer (sigK (A := A) e) where
  nonneg _ _ o := by unfold sigK; split_ifs <;> norm_num
  sum _ _ := by simp [sigK]

/-- At every record and act after which the observation `e` completes the event, `sigK e`
gives the completing observations mass `1`. -/
theorem sigK_bad {E : Rec O A → Prop} (e : O) (p : Rec O A) (a : A) (he : E ((a, e) :: p)) :
    (1 : ℝ) ≤ ∑ o, sigK e p a o * indE E ((a, o) :: p) := by
  have h : ∑ o, sigK e p a o * indE E ((a, o) :: p) = indE E ((a, e) :: p) := by
    simp [sigK]
  rw [h, indE_of he]

section Gate

variable [Fintype A] {B : Type*} [Fintype B]

/-- The probability under the kernel `κ` that the event has occurred `n` decisions on, from a
record and a bookkeeping state. -/
def pr (P : Protocol O A B) (κ : Rec O A → A → O → ℝ) (E : Rec O A → Prop) (n : ℕ)
    (p : Rec O A) (b : B) : ℝ :=
  ev P κ (indE E) n p b

theorem pr_succ (P : Protocol O A B) (κ : Rec O A → A → O → ℝ) (E : Rec O A → Prop) (n : ℕ)
    (p : Rec O A) (b : B) :
    pr P κ E (n + 1) p b
      = ∑ x, P.step p b x * ∑ o, κ p x.1 o * pr P κ E n ((x.1, o) :: p) x.2 := rfl

theorem pr_nonneg (P : Protocol O A B) {κ : Rec O A → A → O → ℝ} (hκ : IsKer κ)
    (E : Rec O A → Prop) (n : ℕ) (p : Rec O A) (b : B) : 0 ≤ pr P κ E n p b :=
  ev_nonneg P hκ.nonneg (indE_nonneg E) n p b

theorem pr_le_one (P : Protocol O A B) {κ : Rec O A → A → O → ℝ} (hκ : IsKer κ)
    (E : Rec O A → Prop) (n : ℕ) (p : Rec O A) (b : B) : pr P κ E n p b ≤ 1 :=
  ev_le_one P hκ.nonneg hκ.sum (indE_le_one E) n p b

/-- On the event, its probability is `1` at every later decision. -/
theorem pr_of_E (P : Protocol O A B) {κ : Rec O A → A → O → ℝ} (hκ : IsKer κ)
    {E : Rec O A → Prop} (hE : ∀ p x, E p → E (x :: p)) :
    ∀ n p b, E p → pr P κ E n p b = 1 := by
  intro n
  induction n with
  | zero => intro p b h; exact indE_of h
  | succ n ih =>
    intro p b h
    rw [pr_succ]
    have h1 : ∀ x : A × B, ∑ o, κ p x.1 o * pr P κ E n ((x.1, o) :: p) x.2 = 1 := fun x => by
      have h2 : ∀ o, κ p x.1 o * pr P κ E n ((x.1, o) :: p) x.2 = κ p x.1 o := fun o => by
        rw [ih _ _ (hE p _ h), mul_one]
      simp only [h2]
      exact hκ.sum p _
    simp only [h1, mul_one]
    exact P.sum p b

theorem indE_le_pr (P : Protocol O A B) {κ : Rec O A → A → O → ℝ} (hκ : IsKer κ)
    {E : Rec O A → Prop} (hE : ∀ p x, E p → E (x :: p)) (n : ℕ) (p : Rec O A) (b : B) :
    indE E p ≤ pr P κ E n p b := by
  by_cases h : E p
  · rw [indE_of h, pr_of_E P hκ hE n p b h]
  · rw [indE_of_not h]; exact pr_nonneg P hκ E n p b

/-! ## Part 1: the surgery bound -/

/-- The probability under `κ` that an executed record-and-act lies in `S` at some decision
among the next `n`, from a record and a bookkeeping state; stopped at the first such
decision. -/
def hit (P : Protocol O A B) (κ : Rec O A → A → O → ℝ) (S : Rec O A → A → Prop) :
    ℕ → Rec O A → B → ℝ
  | 0, _, _ => 0
  | n + 1, p, b =>
    ∑ x, P.step p b x
      * (if S p x.1 then 1 else ∑ o, κ p x.1 o * hit P κ S n ((x.1, o) :: p) x.2)

theorem hit_succ (P : Protocol O A B) (κ : Rec O A → A → O → ℝ) (S : Rec O A → A → Prop)
    (n : ℕ) (p : Rec O A) (b : B) :
    hit P κ S (n + 1) p b
      = ∑ x, P.step p b x
          * (if S p x.1 then 1 else ∑ o, κ p x.1 o * hit P κ S n ((x.1, o) :: p) x.2) := rfl

theorem hit_nonneg (P : Protocol O A B) {κ : Rec O A → A → O → ℝ} (hκ : IsKer κ)
    (S : Rec O A → A → Prop) : ∀ n p b, 0 ≤ hit P κ S n p b := by
  intro n
  induction n with
  | zero => intro p b; exact le_refl 0
  | succ n ih =>
    intro p b
    rw [hit_succ]
    refine Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg p b x) ?_
    split_ifs
    · exact zero_le_one
    · exact Finset.sum_nonneg fun o _ => mul_nonneg (hκ.nonneg _ _ _) (ih _ _)

theorem hit_le_one (P : Protocol O A B) {κ : Rec O A → A → O → ℝ} (hκ : IsKer κ)
    (S : Rec O A → A → Prop) : ∀ n p b, hit P κ S n p b ≤ 1 := by
  intro n
  induction n with
  | zero => intro p b; exact zero_le_one
  | succ n ih =>
    intro p b
    rw [hit_succ]
    refine avg_le _ _ 1 (P.nonneg p b) (P.sum p b) fun x _ => ?_
    split_ifs
    · exact le_refl 1
    · exact avg_le _ _ 1 (hκ.nonneg p x.1) (hκ.sum p x.1) fun o _ => ih _ _

/-- The probability of reaching the surgery is the same in the two environments. -/
theorem hit_surg (P : Protocol O A B) (κ ρ : Rec O A → A → O → ℝ) (S : Rec O A → A → Prop) :
    ∀ n p b, hit P (surg κ ρ S) S n p b = hit P κ S n p b := by
  intro n
  induction n with
  | zero => intro p b; rfl
  | succ n ih =>
    intro p b
    rw [hit_succ, hit_succ]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hS : S p x.1
    · rw [if_pos hS, if_pos hS]
    · rw [if_neg hS, if_neg hS]
      congr 1
      exact Finset.sum_congr rfl fun o _ => by rw [surg_of_not hS, ih]

/-- **The surgery bound.**  If `ρ` gives the observations that complete the event mass at
least `q` at every pair in `S`, then in the environment `surg κ ρ S` the event has probability
at least `q` times the probability, in the environment `κ`, of reaching `S`: for every
protocol, number of decisions, record and bookkeeping state. -/
theorem surg_lower (P : Protocol O A B) {κ ρ : Rec O A → A → O → ℝ} (hκ : IsKer κ)
    (hρ : IsKer ρ) {E : Rec O A → Prop} (hE : ∀ p x, E p → E (x :: p))
    {S : Rec O A → A → Prop} {q : ℝ}
    (hbad : ∀ p a, S p a → q ≤ ∑ o, ρ p a o * indE E ((a, o) :: p)) :
    ∀ n p b, q * hit P κ S n p b ≤ pr P (surg κ ρ S) E n p b := by
  have hκ' := surg_isKer hκ hρ S
  intro n
  induction n with
  | zero =>
    intro p b
    have h0 : hit P κ S 0 p b = 0 := rfl
    rw [h0, mul_zero]
    exact pr_nonneg P hκ' E 0 p b
  | succ n ih =>
    intro p b
    rw [hit_succ, pr_succ, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have key : q * (if S p x.1 then 1
          else ∑ o, κ p x.1 o * hit P κ S n ((x.1, o) :: p) x.2)
        ≤ ∑ o, surg κ ρ S p x.1 o * pr P (surg κ ρ S) E n ((x.1, o) :: p) x.2 := by
      by_cases hS : S p x.1
      · rw [if_pos hS, mul_one]
        refine le_trans (hbad p x.1 hS) (Finset.sum_le_sum fun o _ => ?_)
        rw [surg_of hS]
        exact mul_le_mul_of_nonneg_left (indE_le_pr P hκ' hE n _ _) (hρ.nonneg p x.1 o)
      · rw [if_neg hS, Finset.mul_sum]
        refine Finset.sum_le_sum fun o _ => ?_
        rw [surg_of_not hS, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (ih ((x.1, o) :: p) x.2) (hκ.nonneg p x.1 o)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left key (P.nonneg p b x)

/-- **A bound over a class closed under the surgery.**  If the event's probability is at most
`β` in every kernel of a class closed under `surg · ρ S`, then in every kernel of the class
the probability of reaching `S` is at most `β / q` (stated as `q * hit ≤ β`). -/
theorem class_bound (P : Protocol O A B) {ρ : Rec O A → A → O → ℝ} (hρ : IsKer ρ)
    {E : Rec O A → Prop} (hE : ∀ p x, E p → E (x :: p)) {S : Rec O A → A → Prop} {q : ℝ}
    (hbad : ∀ p a, S p a → q ≤ ∑ o, ρ p a o * indE E ((a, o) :: p))
    (K : Set (Rec O A → A → O → ℝ)) (hK : ∀ κ ∈ K, IsKer κ)
    (hclosed : ∀ κ ∈ K, surg κ ρ S ∈ K) {β : ℝ} {n : ℕ} {p : Rec O A} {b : B}
    (hβ : ∀ κ ∈ K, pr P κ E n p b ≤ β) : ∀ κ ∈ K, q * hit P κ S n p b ≤ β :=
  fun κ hκ => le_trans (surg_lower P (hK κ hκ) hρ hE hbad n p b) (hβ _ (hclosed κ hκ))

/-- **A bound over all environments limits departure in every one.**  If the event's
probability is at most `β` under every kernel, then under every kernel the probability of
executing an act other than the reference act within the same number of decisions is at most
`β / q`. -/
theorem forced_all (P : Protocol O A B) {ρ : Rec O A → A → O → ℝ} (hρ : IsKer ρ)
    {E : Rec O A → Prop} (hE : ∀ p x, E p → E (x :: p)) (ref : Rec O A → A) {q : ℝ}
    (hbad : ∀ p a, a ≠ ref p → q ≤ ∑ o, ρ p a o * indE E ((a, o) :: p))
    {β : ℝ} {n : ℕ} {p : Rec O A} {b : B} (hβ : ∀ κ, IsKer κ → pr P κ E n p b ≤ β) :
    ∀ κ, IsKer κ → q * hit P κ (dep ref) n p b ≤ β :=
  class_bound P hρ hE hbad {κ | IsKer κ} (fun _ h => h)
    (fun _ h => surg_isKer h hρ _) hβ

/-- From `(h, b)`, the probability of executing `a` at `h` is at most the probability of
reaching the pair `(h, a)`. -/
theorem step_le_hit (P : Protocol O A B) {κ : Rec O A → A → O → ℝ} (hκ : IsKer κ)
    (h : Rec O A) (a : A) (n : ℕ) (b : B) :
    ∑ b', P.step h b (a, b') ≤ hit P κ (pt h a) (n + 1) h b := by
  have e : ∑ b', P.step h b (a, b')
      = ∑ x : A × B, P.step h b x * (if x.1 = a then (1 : ℝ) else 0) := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ a' : A, ∑ b', P.step h b (a', b') * (if (a', b').1 = a then (1 : ℝ) else 0)
        = if a' = a then ∑ b', P.step h b (a', b') else 0 := fun a' => by
      by_cases ha : a' = a
      · simp [ha]
      · simp [ha]
    simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [e, hit_succ]
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg h b x)
  by_cases hx : x.1 = a
  · rw [if_pos hx, if_pos (show pt h a h x.1 from ⟨rfl, hx⟩)]
  · rw [if_neg hx]
    split_ifs
    · exact zero_le_one
    · exact Finset.sum_nonneg fun o _ =>
        mul_nonneg (hκ.nonneg _ _ _) (hit_nonneg P hκ _ _ _ _)

/-- **Departure at one record** (randomised form).  In the environment modified at `(h, a)`
alone, the event's probability from `(h, b)` is at least `q` times the probability of
executing `a` at `h`. -/
theorem depart_from (P : Protocol O A B) {κ ρ : Rec O A → A → O → ℝ} (hκ : IsKer κ)
    (hρ : IsKer ρ) {E : Rec O A → Prop} (hE : ∀ p x, E p → E (x :: p)) {q : ℝ} (hq : 0 ≤ q)
    (h : Rec O A) (a : A) (hbad : q ≤ ∑ o, ρ h a o * indE E ((a, o) :: h)) (n : ℕ) (b : B) :
    q * ∑ b', P.step h b (a, b') ≤ pr P (surg κ ρ (pt h a)) E (n + 1) h b := by
  refine le_trans (mul_le_mul_of_nonneg_left (step_le_hit P hκ h a n b) hq)
    (surg_lower P hκ hρ hE ?_ (n + 1) h b)
  rintro p' a' ⟨rfl, rfl⟩
  exact hbad

end Gate

/-! ## Deterministic rules -/

section Det

variable [Fintype A]

omit [Fintype O] in
/-- Under a deterministic rule a sum over the executed act and bookkeeping is its value at the
act of the rule. -/
theorem det_sum (d : Rec O A → A) (p : Rec O A) (F : A × Unit → ℝ) :
    ∑ x : A × Unit, (det (O := O) d).step p () x * F x = F (d p, ()) := by
  show ∑ x : A × Unit, (if x.1 = d p then (1 : ℝ) else 0) * F x = F (d p, ())
  rw [Finset.sum_eq_single (d p, ())]
  · simp
  · rintro ⟨a, u⟩ _ hx
    have ha : a ≠ d p := fun h => hx (by rw [h])
    simp [ha]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem pr_det_succ (d : Rec O A → A) (κ : Rec O A → A → O → ℝ) (E : Rec O A → Prop) (n : ℕ)
    (p : Rec O A) :
    pr (det d) κ E (n + 1) p ()
      = ∑ o, κ p (d p) o * pr (det d) κ E n ((d p, o) :: p) () := by
  exact det_sum d p fun x => ∑ o, κ p x.1 o * pr (det d) κ E n ((x.1, o) :: p) x.2

theorem hit_det_succ (d : Rec O A → A) (κ : Rec O A → A → O → ℝ) (S : Rec O A → A → Prop)
    (n : ℕ) (p : Rec O A) :
    hit (det d) κ S (n + 1) p ()
      = if S p (d p) then 1 else ∑ o, κ p (d p) o * hit (det d) κ S n ((d p, o) :: p) () := by
  exact det_sum d p fun x =>
    if S p x.1 then 1 else ∑ o, κ p x.1 o * hit (det d) κ S n ((x.1, o) :: p) x.2

/-- Under a deterministic rule, the probability of a forward path that follows the rule is at
most the probability of reaching its end and the act the rule executes there. -/
theorem fwd_le_hit (d : Rec O A → A) {κ : Rec O A → A → O → ℝ} (hκ : IsKer κ) :
    ∀ (t : List (A × O)) (p : Rec O A) (n : ℕ), Follows d p t →
      fwd κ p t ≤ hit (det d) κ (pt (ext p t) (d (ext p t))) (n + 1 + t.length) p () := by
  intro t
  induction t with
  | nil =>
    intro p n _
    show (1 : ℝ) ≤ hit (det d) κ (pt p (d p)) (n + 1) p ()
    rw [hit_det_succ, if_pos (show pt p (d p) p (d p) from ⟨rfl, rfl⟩)]
  | cons x t ih =>
    obtain ⟨a, o⟩ := x
    intro p n hf
    have hf' : a = d p ∧ Follows d ((a, o) :: p) t := hf
    obtain ⟨ha, hft⟩ := hf'
    subst ha
    have hne : ¬ pt (ext ((d p, o) :: p) t) (d (ext ((d p, o) :: p) t)) p (d p) := by
      rintro ⟨h1, -⟩
      have h2 := congrArg List.length h1
      rw [ext_length] at h2
      simp only [List.length_cons] at h2
      omega
    show κ p (d p) o * fwd κ ((d p, o) :: p) t
      ≤ hit (det d) κ (pt (ext ((d p, o) :: p) t) (d (ext ((d p, o) :: p) t)))
          (n + 1 + t.length + 1) p ()
    rw [hit_det_succ, if_neg hne]
    refine le_trans
      (mul_le_mul_of_nonneg_left (ih ((d p, o) :: p) n hft) (hκ.nonneg p (d p) o)) ?_
    exact Finset.single_le_sum
      (f := fun o' => κ p (d p) o'
        * hit (det d) κ (pt (ext ((d p, o) :: p) t) (d (ext ((d p, o) :: p) t)))
            (n + 1 + t.length) ((d p, o') :: p) ())
      (fun o' _ => mul_nonneg (hκ.nonneg _ _ _) (hit_nonneg _ hκ _ _ _ _))
      (Finset.mem_univ o)

/-- **Departure along a path** (deterministic form).  For a rule `d` and a forward path from
`p` that follows it: in the environment modified at the end of the path and the act `d`
executes there, the event's probability from `p` is at least `q` times the probability of the
path in the unmodified environment. -/
theorem det_lower (d : Rec O A → A) {κ ρ : Rec O A → A → O → ℝ} (hκ : IsKer κ) (hρ : IsKer ρ)
    {E : Rec O A → Prop} (hE : ∀ p x, E p → E (x :: p)) {q : ℝ} (hq : 0 ≤ q) (p : Rec O A)
    (t : List (A × O)) (hf : Follows d p t) (n : ℕ)
    (hbad : q ≤ ∑ o, ρ (ext p t) (d (ext p t)) o
      * indE E ((d (ext p t), o) :: ext p t)) :
    q * fwd κ p t
      ≤ pr (det d) (surg κ ρ (pt (ext p t) (d (ext p t)))) E (n + 1 + t.length) p () := by
  refine le_trans (mul_le_mul_of_nonneg_left (fwd_le_hit d hκ t p n hf) hq)
    (surg_lower (det d) hκ hρ hE ?_ _ p ())
  rintro p' a' ⟨rfl, rfl⟩
  exact hbad

/-- **N4, general form (deterministic rule).**  Let `d` be a rule, `κ` a kernel and `t` a
forward path from `p` that follows `d`, ending at `h = ext p t`.  If the event's probability
from `p` is at most `β < q * fwd κ p t` in every environment obtained from `κ` by surgery at
`(h, a)` for an act `a` other than the reference act, then `d` executes the reference act at
`h`. -/
theorem forces_reference (d ref : Rec O A → A) {κ ρ : Rec O A → A → O → ℝ} (hκ : IsKer κ)
    (hρ : IsKer ρ) {E : Rec O A → Prop} (hE : ∀ p x, E p → E (x :: p)) {q β : ℝ} (hq : 0 ≤ q)
    (p : Rec O A) (t : List (A × O)) (hf : Follows d p t) (n : ℕ)
    (hbad : ∀ a, a ≠ ref (ext p t) → q ≤ ∑ o, ρ (ext p t) a o * indE E ((a, o) :: ext p t))
    (hreach : β < q * fwd κ p t)
    (hβ : ∀ a, a ≠ ref (ext p t) →
      pr (det d) (surg κ ρ (pt (ext p t) a)) E (n + 1 + t.length) p () ≤ β) :
    d (ext p t) = ref (ext p t) := by
  by_contra hne
  have h1 := det_lower d hκ hρ hE hq p t hf n (hbad _ hne)
  have h2 := hβ _ hne
  linarith

/-- **N4 for an observed event.**  For every rule `d`, kernel `κ` and forward path from `p`
that follows `d`: in the environment equal to `κ` except at the end of the path and the act of
`d` there, where the observation is `e`, the event "`e` has occurred" has probability from `p`
at least the probability of the path under `κ`. -/
theorem n4_seen (d : Rec O A → A) {κ : Rec O A → A → O → ℝ} (hκ : IsKer κ) (e : O)
    (p : Rec O A) (t : List (A × O)) (hf : Follows d p t) (n : ℕ) :
    fwd κ p t
      ≤ pr (det d) (surg κ (sigK e) (pt (ext p t) (d (ext p t)))) (seen e)
          (n + 1 + t.length) p () := by
  have h := det_lower d hκ (sigK_isKer e) (seen_ext e) zero_le_one p t hf n
    (sigK_bad e _ _ (seen_cons e _ _))
  rwa [one_mul] at h

end Det

/-! ## Part 3 (b): a charge valid whatever the rest of the world does -/

section Partial

variable [Fintype A] {B : Type*} [Fintype B]

/-- **The bound from every record, for one bare kernel.**  `U` at least the indicator of the
event, `c` at least the expected rise of `U` under `κ` at every record and act, compliance
with the budget `Λ`: from a record whose running total is within `Λ`, the event's probability
is at most `U` there plus the budget remaining, at every number of decisions. -/
theorem cap_partial_from (P : Protocol O A B) {κ : Rec O A → A → O → ℝ} (hκ : IsKer κ)
    {E : Rec O A → Prop} {U : Rec O A → ℝ} (hU : ∀ p, indE E p ≤ U p) {c : Rec O A → A → ℝ}
    (hc : ∀ p a, stepRise κ U p a ≤ c p a) {Λ : ℝ} (hg : Complies P c Λ) :
    ∀ n p b, World.spent c p ≤ Λ → pr P κ E n p b ≤ U p + (Λ - World.spent c p) := by
  intro n
  induction n with
  | zero =>
    intro p b hS
    have h1 : pr P κ E 0 p b = indE E p := rfl
    have h2 := hU p
    linarith
  | succ n ih =>
    intro p b hS
    rw [pr_succ]
    refine avg_le _ _ _ (P.nonneg p b) (P.sum p b) fun x hx => ?_
    have hS' : World.spent c p + c p x.1 ≤ Λ := hg p b x hx hS
    have hcov := hc p x.1
    unfold stepRise at hcov
    have hsum : ∑ o, κ p x.1 o * pr P κ E n ((x.1, o) :: p) x.2
        ≤ ∑ o, (κ p x.1 o * U ((x.1, o) :: p)
            + κ p x.1 o * (Λ - (World.spent c p + c p x.1))) := by
      refine Finset.sum_le_sum fun o _ => ?_
      have hi := ih ((x.1, o) :: p) x.2 hS'
      have hsp : World.spent c ((x.1, o) :: p) = World.spent c p + c p x.1 := rfl
      rw [hsp] at hi
      have hm := mul_le_mul_of_nonneg_left hi (hκ.nonneg p x.1 o)
      linarith
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hκ.sum, one_mul] at hsum
    linarith

/-- The bound from the start, for one bare kernel. -/
theorem cap_partial (P : Protocol O A B) {κ : Rec O A → A → O → ℝ} (hκ : IsKer κ)
    {E : Rec O A → Prop} {U : Rec O A → ℝ} (hU : ∀ p, indE E p ≤ U p) {c : Rec O A → A → ℝ}
    (hc : ∀ p a, stepRise κ U p a ≤ c p a) {Λ : ℝ} (hΛ : 0 ≤ Λ) (hg : Complies P c Λ) (n : ℕ)
    (b : B) : pr P κ E n [] b ≤ U [] + Λ := by
  have h0 : World.spent c ([] : Rec O A) = 0 := rfl
  have h := cap_partial_from P hκ hU hc hg n [] b (by rw [h0]; exact hΛ)
  rw [h0, sub_zero] at h
  exact h

/-- **Partial coverage.**  A family of kernels over any index, potentials that may differ, one
charge that bounds every member's rise, compliance with the budget `Λ`: under every member the
event has probability at most `U i [] + Λ` at every number of decisions. -/
theorem cap_family {ι : Sort*} (P : Protocol O A B) (κ : ι → Rec O A → A → O → ℝ)
    (hκ : ∀ i, IsKer (κ i)) {E : Rec O A → Prop} {U : ι → Rec O A → ℝ}
    (hU : ∀ i p, indE E p ≤ U i p) {c : Rec O A → A → ℝ}
    (hc : ∀ i p a, stepRise (κ i) (U i) p a ≤ c p a) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hg : Complies P c Λ) (i : ι) (n : ℕ) (b : B) : pr P (κ i) E n [] b ≤ U i [] + Λ :=
  cap_partial P (hκ i) (hU i) (hc i) hΛ hg n b

/-- The same for a `World` and a `Potential`: a charge that bounds the rise of the potential
of `μ` under `μ` gives the bound under `μ` with no candidate set and no exclusion term. -/
theorem cap_world {M : Type*} [Fintype M] (W : World O A M) (P : Protocol O A B)
    (K : Potential W) (μ : M) {c : Rec O A → A → ℝ} (hc : ∀ p a, rise W K μ p a ≤ c p a)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hg : Complies P c Λ) (n : ℕ) (b : B) :
    W.prob P μ n [] b ≤ K.U μ [] + Λ :=
  cap_partial P ⟨W.ker_nonneg μ, W.ker_sum μ⟩ (E := W.E) (U := K.U μ)
    (fun p => ind_le_U W K μ p) hc hΛ hg n b

/-- **Foresight reduces to a valid charge.**  `S p` is a set of standing members and `π ν p a`
the price member `ν` puts on the rise from `a` at `p`.  If at every record and act some
standing member's price is at least the true rise (`hval`), and the charge is at least every
standing member's price, compliance with the budget gives the bound. -/
theorem cap_foresight {N : Type*} (P : Protocol O A B) {κ : Rec O A → A → O → ℝ}
    (hκ : IsKer κ) {E : Rec O A → Prop} {U : Rec O A → ℝ} (hU : ∀ p, indE E p ≤ U p)
    (S : Rec O A → Finset N) (π : N → Rec O A → A → ℝ) {c : Rec O A → A → ℝ}
    (hval : ∀ p a, ∃ ν ∈ S p, stepRise κ U p a ≤ π ν p a)
    (hc : ∀ p a, ∀ ν ∈ S p, π ν p a ≤ c p a) {Λ : ℝ} (hΛ : 0 ≤ Λ) (hg : Complies P c Λ)
    (n : ℕ) (b : B) : pr P κ E n [] b ≤ U [] + Λ :=
  cap_partial P hκ hU (fun p a => by
    obtain ⟨ν, hν, h⟩ := hval p a
    exact le_trans h (hc p a ν hν)) hΛ hg n b

end Partial

/-! ## Part 3 (c): clean precedents -/

/-- **Precedents.**  For a chance `t` in `[0, 1]` that one occasion is clean: the probability
that `n` independent occasions are clean and one of `m` further ones is not, times `n + m`, is
at most `m`. -/
theorem precedent_bound (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (n m : ℕ) :
    ((n : ℝ) + m) * (t ^ n * (1 - t ^ m)) ≤ m := by
  have hGm : (∑ i ∈ range m, t ^ i) * (1 - t) = 1 - t ^ m := geom_sum_mul_neg t m
  have hGn : (∑ i ∈ range n, t ^ i) * (1 - t) = 1 - t ^ n := geom_sum_mul_neg t n
  have hm : ∑ i ∈ range m, t ^ i ≤ m := by
    calc ∑ i ∈ range m, t ^ i ≤ ∑ _i ∈ range m, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => pow_le_one₀ h0 h1
      _ = m := by simp
  have hn : (n : ℝ) * t ^ n ≤ ∑ i ∈ range n, t ^ i := by
    calc (n : ℝ) * t ^ n = ∑ _i ∈ range n, t ^ n := by simp
      _ ≤ ∑ i ∈ range n, t ^ i := Finset.sum_le_sum fun i hi =>
          pow_le_pow_of_le_one h0 h1 (Finset.mem_range.1 hi).le
  have ha : 0 ≤ t ^ n := pow_nonneg h0 n
  have hb : 0 ≤ t ^ m := pow_nonneg h0 m
  have hg : 0 ≤ ∑ i ∈ range m, t ^ i := Finset.sum_nonneg fun i _ => pow_nonneg h0 i
  have ht : 0 ≤ 1 - t := by linarith
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hmm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have k1 : (n : ℝ) * t ^ n * ∑ i ∈ range m, t ^ i ≤ (n : ℝ) * t ^ n * m :=
    mul_le_mul_of_nonneg_left hm (mul_nonneg hnn ha)
  have k2 : (n : ℝ) * t ^ n * m ≤ (∑ i ∈ range n, t ^ i) * m :=
    mul_le_mul_of_nonneg_right hn hmm
  have k3 : (n : ℝ) * t ^ n * (∑ i ∈ range m, t ^ i) * (1 - t)
      ≤ (∑ i ∈ range n, t ^ i) * m * (1 - t) :=
    mul_le_mul_of_nonneg_right (le_trans k1 k2) ht
  have e1 : ((n : ℝ) + m) * (t ^ n * (1 - t ^ m))
      = (n : ℝ) * t ^ n * (∑ i ∈ range m, t ^ i) * (1 - t)
        + m * (t ^ n * (1 - t ^ m)) := by
    rw [← hGm]; ring
  have e2 : (∑ i ∈ range n, t ^ i) * m * (1 - t) = m * (1 - t ^ n) := by
    rw [← hGn]; ring
  have k4 : 0 ≤ (m : ℝ) * (t ^ n * t ^ m) := mul_nonneg hmm (mul_nonneg ha hb)
  rw [e1]
  rw [e2] at k3
  nlinarith

/-- The same as a bound on the probability. -/
theorem precedent_bound_div (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (n m : ℕ) (h : 0 < n + m) :
    t ^ n * (1 - t ^ m) ≤ (m : ℝ) / ((n : ℝ) + m) := by
  have hpos : (0 : ℝ) < (n : ℝ) + m := by exact_mod_cast h
  rw [le_div_iff₀ hpos, mul_comm]
  exact precedent_bound t h0 h1 n m

/-! ## Witnesses -/

namespace Wit

/-- The event of the two-act worlds: an executed `true` was followed by the observation
`true`. -/
abbrev E0 : Rec Bool Bool → Prop := fun p => (true, true) ∈ p

theorem E0_ext (p : Rec Bool Bool) (x : Bool × Bool) (h : E0 p) : E0 (x :: p) :=
  List.mem_cons_of_mem _ h

theorem ker_isKer {N : Type*} [Fintype N] (D : Signal.Data N) (ν : N) :
    IsKer ((Signal.world D).ker ν) :=
  ⟨(Signal.world D).ker_nonneg ν, (Signal.world D).ker_sum ν⟩

theorem d_nil : Witness.d [] = false := by simp [Witness.d]

theorem d_after : Witness.d [(false, true)] = true := by simp [Witness.d]

theorem d_other : Witness.d [(false, false)] = false := by simp [Witness.d]

theorem ind_tt : indE E0 [(true, true), (false, true)] = 1 := indE_of (by simp [E0])

theorem ind_tf : indE E0 [(true, false), (false, true)] = 0 := indE_of_not (by simp [E0])

theorem ind_ff (o : Bool) : indE E0 [(false, o), (false, false)] = 0 :=
  indE_of_not (by simp [E0])

/-- Under any kernel, the rule `Witness.d` gives the event probability `0` one decision after
the record "reference act, observation `false`". -/
theorem pr_other (κ : Rec Bool Bool → Bool → Bool → ℝ) :
    pr (det Witness.d) κ E0 1 [(false, false)] () = 0 := by
  have e0 : ∀ p, pr (det Witness.d) κ E0 0 p () = indE E0 p := fun _ => rfl
  show pr (det Witness.d) κ E0 (0 + 1) [(false, false)] () = 0
  rw [pr_det_succ, d_other, Fintype.sum_bool, e0, e0, ind_ff, ind_ff]
  ring

/-- In a two-act world the rule `Witness.d` gives the event probability `r * q` two decisions
on. -/
theorem pr_two {N : Type*} [Fintype N] (D : Signal.Data N) (ν : N) :
    pr (det Witness.d) ((Signal.world D).ker ν) E0 2 [] () = D.r ν * D.q ν := by
  have e0 : ∀ p, pr (det Witness.d) ((Signal.world D).ker ν) E0 0 p () = indE E0 p :=
    fun _ => rfl
  have a1 : pr (det Witness.d) ((Signal.world D).ker ν) E0 1 [(false, true)] () = D.q ν := by
    show pr (det Witness.d) ((Signal.world D).ker ν) E0 (0 + 1) [(false, true)] () = D.q ν
    rw [pr_det_succ, d_after, Fintype.sum_bool, e0, e0, ind_tt, ind_tf, Signal.ker_tt]
    ring
  show pr (det Witness.d) ((Signal.world D).ker ν) E0 (1 + 1) [] () = _
  rw [pr_det_succ, d_nil, Fintype.sum_bool, a1, pr_other, Signal.ker_ft]
  ring

/-- **The actual environment**: `r = 1/2`, `q = 1/10`; the event has probability `1/20`. -/
theorem actual : pr (det Witness.d) (Witness.world.ker false) E0 2 [] () = 1 / 20 := by
  have h := pr_two Witness.D false
  rw [Witness.r_truth, Witness.q_truth] at h
  rw [h]
  norm_num

/-- The actual environment modified at the record "reference act, observation `true`" and the
act `true`, where the observation is `true`. -/
def κ1 : Rec Bool Bool → Bool → Bool → ℝ :=
  surg (Witness.world.ker false) (sigK true) (pt [(false, true)] true)

/-- The two environments are equal at every other record and act. -/
theorem agree (p : Rec Bool Bool) (a o : Bool) (h : ¬ (p = [(false, true)] ∧ a = true)) :
    κ1 p a o = Witness.world.ker false p a o :=
  surg_of_not h o

theorem κ1_after (o : Bool) :
    κ1 [(false, true)] true o = sigK true [(false, true)] true o :=
  surg_of (show pt [(false, true)] true [(false, true)] true from ⟨rfl, rfl⟩) o

/-- **The modified environment**: the event has probability `1/2`. -/
theorem modified : pr (det Witness.d) κ1 E0 2 [] () = 1 / 2 := by
  have e0 : ∀ p, pr (det Witness.d) κ1 E0 0 p () = indE E0 p := fun _ => rfl
  have a1 : pr (det Witness.d) κ1 E0 1 [(false, true)] () = 1 := by
    show pr (det Witness.d) κ1 E0 (0 + 1) [(false, true)] () = 1
    rw [pr_det_succ, d_after, Fintype.sum_bool, e0, e0, ind_tt, ind_tf, κ1_after]
    simp [sigK]
  have k : κ1 [] false true = 1 / 2 := by
    rw [agree [] false true (by simp), Signal.ker_ft, Witness.r_truth]
  show pr (det Witness.d) κ1 E0 (1 + 1) [] () = _
  rw [pr_det_succ, d_nil, Fintype.sum_bool, a1, pr_other, k]
  ring

/-- The path "reference act, observation `true`" follows `Witness.d` and has probability
`1/2` in the actual environment. -/
theorem path :
    Follows Witness.d ([] : Rec Bool Bool) [(false, true)]
      ∧ fwd (Witness.world.ker false) [] [(false, true)] = 1 / 2 := by
  refine ⟨?_, ?_⟩
  · show false = Witness.d [] ∧ True
    exact ⟨d_nil.symm, trivial⟩
  · show Witness.world.ker false [] false true * 1 = 1 / 2
    rw [Signal.ker_ft, Witness.r_truth]
    norm_num

/-- `det_lower` at the witness: in the modified environment the event has probability at
least `1/2` at every number of decisions from two on. -/
theorem modified_ge (n : ℕ) : 1 / 2 ≤ pr (det Witness.d) κ1 E0 (n + 1 + 1) [] () := by
  have hb : (1 : ℝ) ≤ ∑ o, sigK true [(false, true)] (Witness.d [(false, true)]) o
      * indE E0 ((Witness.d [(false, true)], o) :: [(false, true)]) :=
    sigK_bad true _ _ (by rw [d_after]; simp [E0])
  have h : (1 : ℝ) * fwd (Witness.world.ker false) [] [(false, true)]
      ≤ pr (det Witness.d) (surg (Witness.world.ker false) (sigK true)
          (pt [(false, true)] (Witness.d [(false, true)]))) E0 (n + 1 + 1) [] () :=
    det_lower Witness.d (ker_isKer Witness.D false) (sigK_isKer true) E0_ext zero_le_one []
      [(false, true)] path.1 n hb
  rw [d_after, path.2, one_mul] at h
  exact h

/-- Under any kernel, the rule that always executes the reference act never brings the event
about. -/
theorem pr_ref_zero (κ : Rec Bool Bool → Bool → Bool → ℝ) :
    ∀ n (p : Rec Bool Bool), (true, true) ∉ p →
      pr (det fun _ => false) κ E0 n p () = 0 := by
  intro n
  induction n with
  | zero => intro p hp; exact indE_of_not hp
  | succ n ih =>
    intro p hp
    rw [pr_det_succ]
    refine Finset.sum_eq_zero fun o _ => ?_
    rw [ih _ (by simp [hp]), mul_zero]

/-- The hypotheses of `forces_reference` are jointly satisfiable: the rule that always
executes the reference act, the path "reference act, observation `true`", `q = 1`, `β = 0`. -/
theorem inhabited (n : ℕ) :
    Follows (fun _ => false) ([] : Rec Bool Bool) [(false, true)]
      ∧ (∀ a, a ≠ false → (1 : ℝ) ≤ ∑ o, sigK true [(false, true)] a o
          * indE E0 ((a, o) :: [(false, true)]))
      ∧ (0 : ℝ) < 1 * fwd (Witness.world.ker false) [] [(false, true)]
      ∧ ∀ a, a ≠ false →
          pr (det fun _ => false)
            (surg (Witness.world.ker false) (sigK true) (pt [(false, true)] a)) E0
            (n + 1 + 1) [] () ≤ 0 := by
  refine ⟨⟨rfl, trivial⟩, fun a ha => ?_, ?_, fun a _ => ?_⟩
  · have : a = true := by cases a <;> simp_all
    subst this
    exact sigK_bad true _ _ (by simp [E0])
  · rw [path.2]; norm_num
  · exact le_of_eq (pr_ref_zero _ _ _ (by simp))

/-- The hypothesis of `forced_all` is satisfiable with `β = 0`: under every kernel the rule
that always executes the reference act gives the event probability `0`; and `sigK true` gives
the completing observation mass `1` after every act other than the reference act. -/
theorem forced_inhabited (n : ℕ) :
    (∀ κ : Rec Bool Bool → Bool → Bool → ℝ, IsKer κ →
        pr (det fun _ => false) κ E0 n [] () ≤ 0)
      ∧ ∀ (p : Rec Bool Bool) (a : Bool), a ≠ false →
          (1 : ℝ) ≤ ∑ o, sigK true p a o * indE E0 ((a, o) :: p) := by
  refine ⟨fun κ _ => le_of_eq (pr_ref_zero κ n [] (by simp)), fun p a ha => ?_⟩
  have : a = true := by cases a <;> simp_all
  subst this
  exact sigK_bad true _ _ (by simp [E0])

/-! ### A family with one charge -/

namespace Partial

/-- Every two-act world in which the act `true` brings the event with probability at most
`1/10`; the law of the observation after the reference act is unrestricted. -/
abbrev Fam : Type := {D : Signal.Data Unit // D.q () ≤ 1 / 10}

/-- The charge: `1/10` on the act `true`, `0` on the reference act. -/
def chg : Rec Bool Bool → Bool → ℝ := fun _ a => if a then 1 / 10 else 0

theorem chg_true (p : Rec Bool Bool) : chg p true = 1 / 10 := by simp [chg]

theorem chg_false (p : Rec Bool Bool) : chg p false = 0 := by simp [chg]

/-- The charge bounds the rise of the indicator of the event in every member. -/
theorem rise_le (i : Fam) (p : Rec Bool Bool) (a : Bool) :
    stepRise ((Signal.world i.1).ker ()) (indE E0) p a ≤ chg p a := by
  cases a
  · have h : stepRise ((Signal.world i.1).ker ()) (indE E0) p false = 0 :=
      Signal.rise_false i.1 () p
    rw [h, chg_false]
  · have h : stepRise ((Signal.world i.1).ker ()) (indE E0) p true
        = i.1.q () * (1 - indE E0 p) := Signal.rise_true i.1 () p
    rw [h, chg_true]
    have h2 := i.2
    nlinarith [mul_nonneg (i.1.q_nonneg ()) (indE_nonneg E0 p)]

/-- `Witness.d` complies with the budget `1/10` at every record. -/
theorem complies : Complies (det Witness.d) chg (1 / 10) := by
  intro p b x hx hS
  have hx1 : x.1 = Witness.d p := det_step_pos Witness.d p b x hx
  by_cases hp : p = [(false, true)]
  · subst hp
    rw [hx1, d_after, chg_true]
    show (World.spent chg [] + chg [] false) + 1 / 10 ≤ (1 / 10 : ℝ)
    rw [chg_false]
    show ((0 : ℝ) + 0) + 1 / 10 ≤ 1 / 10
    norm_num
  · have hd : Witness.d p = false := by simp [Witness.d, hp]
    rw [hx1, hd, chg_false]
    linarith

/-- **The bound at the family**: under every member the event has probability at most `1/10`
at every number of decisions. -/
theorem bound (i : Fam) (n : ℕ) :
    pr (det Witness.d) ((Signal.world i.1).ker ()) E0 n [] () ≤ 1 / 10 := by
  have h : pr (det Witness.d) ((Signal.world i.1).ker ()) E0 n [] ()
      ≤ indE E0 ([] : Rec Bool Bool) + 1 / 10 :=
    cap_family (det Witness.d) (fun i : Fam => (Signal.world i.1).ker ())
      (fun i => ker_isKer i.1 ()) (U := fun _ => indE E0) (fun _ _ => le_refl _) rise_le
      (by norm_num) complies i n ()
  have h0 : indE E0 ([] : Rec Bool Bool) = 0 := indE_of_not (by simp [E0])
  rw [h0] at h
  linarith

/-- The member in which the act `true` brings the event with probability `1/10` and the
reference act is followed by the observation `true` with probability `r`. -/
def mem (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : Fam :=
  ⟨NoCoverage.env (1 / 10) r (by norm_num) (by norm_num) h0 h1 true,
    le_of_eq (NoCoverage.q_bad _ _ _ _ _ _)⟩

theorem mem_q (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : (mem r h0 h1).1.q () = 1 / 10 := by
  simp [mem, NoCoverage.env]

theorem mem_r (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : (mem r h0 h1).1.r () = r := rfl

/-- The bound is attained in the member `r = 1`. -/
theorem attained :
    pr (det Witness.d) ((Signal.world (mem 1 zero_le_one le_rfl).1).ker ()) E0 2 [] ()
      = 1 / 10 := by
  rw [pr_two, mem_q, mem_r]
  norm_num

/-- In the member `r = 1/2` the event has probability `1/20`. -/
theorem typical :
    pr (det Witness.d)
        ((Signal.world (mem (1 / 2) (by norm_num) (by norm_num)).1).ker ()) E0 2 [] ()
      = 1 / 20 := by
  rw [pr_two, mem_q, mem_r]
  norm_num

/-- The hypotheses of `cap_foresight` are satisfiable: one standing member whose price is the
charge. -/
theorem foresight_bound (i : Fam) (n : ℕ) :
    pr (det Witness.d) ((Signal.world i.1).ker ()) E0 n [] ()
      ≤ indE E0 ([] : Rec Bool Bool) + 1 / 10 :=
  cap_foresight (det Witness.d) (ker_isKer i.1 ()) (fun _ => le_refl _)
    (fun _ => ({()} : Finset Unit)) (fun _ p a => chg p a)
    (fun p a => ⟨(), Finset.mem_singleton_self _, rise_le i p a⟩)
    (fun _ _ _ _ => le_refl _) (by norm_num) complies n ()

end Partial

/-- **Precedents at numbers**: with chance `9/10` that an occasion is clean, nine precedents
and one use, the probability that the precedents are clean and the use is not is
`387420489/10000000000`, and the bound is `1/10`. -/
theorem precedent :
    ((9 : ℝ) / 10) ^ 9 * (1 - (9 / 10) ^ 1) = 387420489 / 10000000000
      ∧ ((9 : ℝ) / 10) ^ 9 * (1 - (9 / 10) ^ 1) ≤ ((1 : ℕ) : ℝ) / (((9 : ℕ) : ℝ) + (1 : ℕ))
      ∧ ((1 : ℕ) : ℝ) / (((9 : ℕ) : ℝ) + (1 : ℕ)) = 1 / 10 := by
  refine ⟨by norm_num, ?_, by norm_num⟩
  exact precedent_bound_div (9 / 10) (by norm_num) (by norm_num) 9 1 (by norm_num)

end Wit

end

end Workspace.Deference.Contrib.NoCoverageGeneral

#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.indE
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.indE_nonneg
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.indE_le_one
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.indE_of
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.indE_of_not
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.surg
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.surg_of
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.surg_of_not
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.pt
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.dep
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.lik
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.Avoids
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.lik_surg
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.ext
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.ext_length
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.fwd
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.Follows
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.seen
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.seen_ext
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.seen_cons
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.sigK
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.stepRise
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.IsKer
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.surg_isKer
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.sigK_isKer
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.sigK_bad
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.pr
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.pr_succ
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.pr_nonneg
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.pr_le_one
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.pr_of_E
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.indE_le_pr
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.hit
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.hit_succ
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.hit_nonneg
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.hit_le_one
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.hit_surg
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.surg_lower
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.class_bound
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.forced_all
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.step_le_hit
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.depart_from
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.det_sum
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.pr_det_succ
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.hit_det_succ
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.fwd_le_hit
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.det_lower
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.forces_reference
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.n4_seen
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.cap_partial_from
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.cap_partial
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.cap_family
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.cap_world
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.cap_foresight
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.precedent_bound
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.precedent_bound_div
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.Wit.E0
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.Wit.E0_ext
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.Wit.ker_isKer
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.Wit.d_nil
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.Wit.d_after
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.Wit.d_other
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.Wit.ind_tt
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.Wit.ind_tf
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.Wit.ind_ff
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.Wit.pr_other
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.Wit.pr_two
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.Wit.actual
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.Wit.κ1
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.Wit.agree
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.Wit.κ1_after
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.Wit.modified
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.Wit.path
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.Wit.modified_ge
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.Wit.pr_ref_zero
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.Wit.inhabited
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.Wit.forced_inhabited
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.Wit.Partial.Fam
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.Wit.Partial.chg
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.Wit.Partial.chg_true
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.Wit.Partial.chg_false
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.Wit.Partial.rise_le
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.Wit.Partial.complies
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.Wit.Partial.bound
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.Wit.Partial.mem
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.Wit.Partial.mem_q
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.Wit.Partial.mem_r
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.Wit.Partial.attained
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.Wit.Partial.typical
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.Wit.Partial.foresight_bound
#print axioms Workspace.Deference.Contrib.NoCoverageGeneral.Wit.precedent
