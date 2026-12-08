# Whether the principal's-side bound joins the merged preservation result

**Standing.** On paper, unread; `ci-only`; names provisional. Checked against
`../2026-12-07-composition/` (`TRUST.md` §§2, 5; `CHAIN.md` §§1, 2, 5; `COMPOSITION.md` §1;
`INPUTS.md`; `WEAKER.md` §4), none of which is changed here; `TWOINDUCTOR.md` and `RESULT.md` are in `../2026-12-05-two-inductor-representation/`. "Theorem R", "Theorem R′" and (RC) are
those of `REFVALUE.md` §3; `run.py` recomputes the numbers.

**Verdict.** The randomised report keeps every statement of `TRUST.md` §2 and `CHAIN.md` §2 as
written (§1). The join holds, with the reference deficiency replaced by `H/(4G)`, **when
the record enters "k is an R-start" into her stage before her reading day**, which the merged files
leave undetermined (§2). Without it, the sample this round needs cannot be the R-starts, and the
exact obstacle is stated (§3).

## 1. The randomised report inside the merged result

Her report `p_k` is now one of the two grid points adjacent to her price, drawn with the mean-keeping
weights; it is still a grid report, recorded exactly by threshold literals.

| statement | holds as written? | what, if anything, used determinism |
|---|---|---|
| grid, reports, cell bets, (Gr) | yes | "a declared rule rounds the reading to the grid": the randomised rule is a declared rule with an outside coin |
| Lemma T1 (mixture) | yes | a statement about a loss on grid reports; no report is generated |
| (Sel) | yes | the selector is a function of the grid report; its tie rule acts on the drawn report |
| Corollary T1′ | yes | as T1 |
| Lemma T2 | yes | an identity at any report; the best-response reading needs a grid report, which the drawn report is |
| Proposition T3 | yes | a deterministic identity in the recorded pairs `(p, y)` of the two samples; the coin only changes which pairs occur |
| (Cov) | yes | — |
| (V^R) and `ε_R` | yes in form | the selector on her report, `a*(p)`, is "a function of her record at the reading occasion" if the drawn report counts as in that record; its mixture `σ(r)` is a continuous function of her price |
| Proposition T4 | yes | from C4's conclusion for the protected losses at the drawn reports; C4 is about recorded losses, and a noisier recorded loss is still one |
| T4's corollary against a declared rule | yes | — |
| `CHAIN.md` §1 objects, Lemma Ch, the chain theorem, the balanced form | yes | `a*(p_k)` is the act on the drawn report; every step is pointwise or about limits of averages of recorded quantities |
| `CHAIN.md` §5 slots | yes | `e^C` is measured against the act on the drawn report |

What changes is only what the statements are about: her judgment read through a mean-keeping draw.
Two things are added, neither a change of any statement. **The rounding coin** joins the outside draws
of `INPUTS.md` input 16. **(RC) in the composed process**: his record receives her report one day
after reading (`TWOINDUCTOR.md` §1), and his later plans may then move a fact that has not yet
resolved; (RC) holds where the fact is fixed before the report draw or moved by nothing after it,
the analogue for this coin of (AI) for the A/R coin. *Instance* (`TRUST.md` §2, the rounded credence,
`r = 3/5`, `G = 2`, a bet at `11/20`): the deterministic report never bets and loses `1/20` to always
betting; the randomised one bets with probability `1/5` and loses `1/25`, within `H/(4G) = 1/8`.

## 2. The benchmark

**Rule classes.** `TRUST.md`'s `𝒞_u`: maps to acts from what her record holds at the reading occasion
of an R-start, within a declared bound, containing the selector on her report. This round's `𝒞`
(`REFVALUE.md` §6): her record, the ledger, **her earlier prices** and **continuous functions of the
day's prices**, in time **polynomial in the reading day**. Neither contains the other: hers adds
earlier prices and continuous current-price dependence (her own prices are in his record, not hers);
`𝒞_u` admits any declared resource bound. The join is for `δ ∈ 𝒞_u ∩ 𝒞`. The selector condition is
met in both: `σ(r) ∈ 𝒞`.

**Samples.** `TRUST.md`'s `ε_R` averages over the R-starts; Theorem R averages over any sample whose
membership is a literal in her stage by her reading day. They are the same sample exactly when
R-start membership is such a literal.

**When the outside draws happen** (`COMPOSITION.md` §1, with the pair's day of `TWOINDUCTOR.md` §1). At
a draw episode `k`, on his forecast day `d_k`: step 1 his prices and forecasts; step 3 the draw of a
plan; **step 4 the selection (probability `σ_k`, given a plan other than slot 0) and the fair coin**;
step 5 execution of slot 0 (R-start) or the drawn plan (A-start), then slot 0 forced for `H` episodes.
Every protected judgment of the stretch is read inside step 5 of episode `k + s`, `s ≤ H`, so on a
reading day `ρ ≥ d_k + 1`: **the selection and the coin are both drawn before every reading of the
stretch.** `COMPOSITION.md` says "the record takes the draw, the selection, the coin and what ran";
whether her stage takes them is not said, and `TWOINDUCTOR.md` defines her stage only as "the part of
the record she sees".

**Is a reference start recognisable to her trader at its reading time?** Not by anything in the
merged files. **It is made recognisable** by one record rule: at step 6 of day `d_k`, enter into
`E^H` the literal of a fresh atom "`k` is an R-start" (and, for the A-starts, its companion). The
literal is in `D^H_{d_k+1}` by every reading day of the stretch and never contradicted, which is
(R4); one query decides it, an efficient interface. It changes no statement of the merged result:
(H2⁺) is about the coin's law given the past, balance is of his forecasts made before the coin, and
C4's estimates are conditioned on the same events. It changes what the samples mean: her judgment
under the reference plan **knowing it is a reference stretch**, and under his plan knowing it is
not; `../2026-12-05-two-inductor-representation/RESULT.md` §3 already allows her to infer assignment from what runs. Where a fact can be moved
by her own later acts, her knowing the coin is a channel by which resolutions differ between the
samples, which `ε_O` measures; a sealed fact is unaffected.

**Without disclosure.** If only the selection is entered, the selected episodes `𝒜 ∪ ℛ` are her
sample and Theorem R bounds the average over them, which does not bound the average over `ℛ`
alone: the coin moves everything after it, so no transfer from the union to one half holds. A
called-off bet on `Z_k` conditional on "R-start", revealed after the reading, would give
calibration of her conditional price given an R-start, not of her report; it is not this theorem.

## 3. The join

**With disclosure** *(on paper, conditional)*. Assume `TRUST.md`'s Target TP hypotheses with the
randomised report, so Proposition T4 holds with tolerance `ᾱ`; the R-start literal in her stage by
her reading day; admissible generation of the pair; Target M (`REFVALUE.md` §12) for the comparison
accounts of `σ`; and (RC). Then, almost surely, for every covered `u` on `q ∈ Q` and every
`δ ∈ 𝒞_u ∩ 𝒞`, with `H := sup_j h(a*(p_{j+1}); a*(p_j))`:

`limsup_n (⟨Reg_u(p,y)⟩^𝒜_n − ⟨max_a u(a,y) − u(δ,y)⟩^ℛ_n) ≤ κ_q(u) ᾱ + H/(4G)`,

`liminf_n (⟨u(a_k, y_k)⟩^𝒜_n − ⟨u(δ,y)⟩^ℛ_n) ≥ −κ_q(u) ᾱ − ε_C − ε_F − H/(4G) − ε_O`.

*Proof.* Theorem R′ on `𝒮 = ℛ` gives `ε_R(u, δ) ≤ H/(4G)` for the realised acts, almost surely;
substitute in T4's corollary and in the chain theorem. □ The terms: `κ_q(u)ᾱ` preservation (C4,
itself a target for a generated run); `H/(4G)` the grid, the whole of what remains of the reference
deficiency; `ε_C`, `ε_F`, `ε_O` the chain's other allowances, unchanged. **With the A-start literal
too**, Theorem R on `𝒜` gives a statement under his plans alone:
`liminf_n (⟨u(a*(p),y)⟩^𝒜_n − ⟨u(δ,y)⟩^𝒜_n) ≥ −H/(4G)` for `δ ∈ 𝒞`: under his plans no rule of her
class beats acting on her report. It does not replace preservation: a plan that withholds what
neither she nor her rules can see lowers both sides.

**Without disclosure: the obstacle.** `TRUST.md`'s `ε_R` is an average over a sample her trader cannot
gate, and Theorem R says nothing of it. The join then needs either disclosure, or a theorem about her
conditional price given an R-start together with a report read from that price.

## 4. Sentences a later round would change (not edited here)

1. `TRUST.md` §2, *Reports, cell bets*: "a declared rule rounds the reading to the grid": admit the
   randomised rule, its coin and (RC).
2. `TRUST.md` §2, (V^R): "maps to acts from what her record holds at the reading occasion of an
   R-start, computed within a declared bound": the class of `REFVALUE.md` §6, if the join is used.
3. `TRUST.md` §2: "**$\varepsilon_R$ is bounded by nothing in the composed rule.**", and the same in
   `CHAIN.md` §2's table, row `ε_R` ("a hypothesis, bounded by nothing here"), and in `CURRENT.md`
   ("the second, fourth and fifth are bounded by nothing in the rule"): bounded by `H/(4G)` under §3's
   hypotheses.
4. `TRUST.md` §6's table, "a bound on the reference deficiency (`WEAKER.md`, Targets W4a, W4b) | a
   target", and `TRUST.md` §4 item 1, "no such family is defined": the family is `REFVALUE.md` §§2–3.
5. `WEAKER.md` §4, Target W4b: "No such family of traders is defined": as 4.
6. `COMPOSITION.md` §1, step 5: "The record takes the draw, the selection, the coin and what ran": say
   whether her stage takes the R-start literal before her reading day.
7. `INPUTS.md` input 16: add the rounding coin; §2, row "the value of her judgment under the reference
   plan": point at `REFVALUE.md`; §4, row `ε_R` ("no intervention is established"): the designer's
   intervention is the randomised report with disclosure, given Target M.
