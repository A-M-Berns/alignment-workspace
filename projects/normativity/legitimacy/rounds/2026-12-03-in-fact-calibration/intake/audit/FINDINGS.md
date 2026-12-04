# Faithfulness audit: STATEMENT.md (2026-12-03-in-fact-calibration) against CD / RM / CS

Read-only audit of statements, not proofs. `CD` = `CalibratedDegradation.lean`, `RM` =
`ReferenceMeasurement.lean`, `CS` = `ChoiceSplit.lean`, `ED` = `EstimateDegradation.lean`.
Nothing was built or run. Line numbers are of the files at commit `b3ab79f5`.

## Summary

| category | count |
|---|---|
| (b) Lean weaker than the prose | 6 (findings 1, 2, 5, 6, 7, 8) |
| (c) Lean different from the prose | 3 (findings 3, 9, 10) |
| (d) pointer does not establish the claim beside it | 5 (findings 4, 11, 12, 13, 14) |
| (e) no Lean declaration, reads as proved | 1 grouped finding (15), eleven passages |
| (a) faithful | 47 declarations in CD, RM and CS, plus 3 read in ED, listed at the end |

No finding makes a headline theorem false as stated in Lean. The central declarations
(`selection`, `selection_soft`, Claims 1 to 4, `m1_identity`, `m1`, `split_identity`) say
what the prose says, up to the points below. The selection lemma does hold for an arbitrary
`act : ℕ → A`: nothing relates `act` to the prices except the calibration hypotheses.

The gaps cluster in three places: hypotheses that live in structure fields and that the
prose states as facts or omits (1, 2, 3, 5, 6); the necessity examples, which are
arithmetic tables and not statements about the structures the theorems are about (4, 11,
12); and section 9, where the Lean has no horizon, continuation or history (7).

## Findings, most serious first

### 1. Pay and violation forecasts in `[0, 1]` are assumed, not derived — (b)

- **Prose.** §5: "$f_k(a)=\operatorname{clip}_{[-1,1]}(\zeta^a_k/\pi^a_k)$ if $\pi^a_k>0$ …
  For pay and violations $f_k(a)\in[0,1]$ at every price." §10: "the clipped ratios
  $y_k(a)=\operatorname{clip}_{[0,1]}(\zeta^{a,0}_k/\pi^{a,0}_k)$".
- **Lean.** `CD.Setting.Vhat_nonneg`, `Nhat_nonneg` (CD 1137–1138); `RM.TwoArm.y_nonneg`,
  `Vhat_nonneg` (RM 650, 656); `CD.Priced.f_eq` (CD 966).
- **Gap.** In Lean every forecast is the `[−1, 1]` clip of the ratio where the price is
  positive, and non-negativity is a separate structure field. With `ζ ∈ [−1, 1]` (the only
  range `Priced.ζ_abs` imposes) and `π > 0`, the two together force `ζ ≥ 0` wherever
  `π > 0`. The prose states the range as a property of the forecast ("at every price"),
  and in §10 writes a `[0, 1]` clip, which is a different function when `ζ < 0`: the prose
  forecast is then `0`, and the Lean package excludes the case. The claims are proved only
  for prices whose joint price of pay, of violations and (§10) of her loss is non-negative
  wherever the cell's price is positive.
- **Prose change.** §5: say the joint prices of pay and of violations lie in `[0, 1]`, as
  an assumption, and that the range of those forecasts follows from it. §10: say the same
  of $\zeta^{a,b}$, and write the forecast as the ratio clipped to `[−1, 1]`, non-negative
  by that assumption (or keep `[0, 1]` and state $\zeta^{a,b}\ge0$).

### 2. Section 9's horizon, continuation and history are not in the Lean — (b)

- **Prose.** §9: "For a horizon $H\ge0$ … $e_{k,i}(a)$ is his forecast of the change in her
  loss on $i$ over decisions $k,\dots,k+H$ … after $a$ followed by the reference policy,
  less after $\mathrm{ref}_k$ followed by the reference policy", then "**Claims 2 to 4 and
  the lemma** hold with $\mathrm{ref}_k$ in place of $d$ (`RM.RefSetting.feedback`,
  `claim2`, …, `claim4`)."
- **Lean.** `RM.RefSetting` (RM 115), `claim3` (RM 256), `claim4` (RM 283).
- **Gap.** `RefSetting.D i k` is an arbitrary sequence in `[−1, 1]` priced by cells. There
  is no `H`, no continuation and no history. For `H = 0` this is the before-and-after
  setting with a moving reference act, which is what the relabelling proves. For `H > 0`
  the realised difference between "his act then the reference policy" and "the reference
  act then the reference policy" is not observed on one path, so there is no `D` to price;
  the prose's own answer to that is §10. As written, §9 reads as if Claims 2 to 4 hold for
  the horizon-`H` forecasts. The prose already flags that `ref` is a bare sequence; it does
  not flag this.
- **Prose change.** After the pointer list: "In the Lean $D_{k,i}$ is a given sequence of
  realised changes; the claims are those of sections 5 to 7 with a reference act that
  varies by decision. For $H>0$ the change against the reference continuation is not
  observed, and the in-fact statement at a horizon is Claim M1."

### 3. The "equals the outcome" branch of the forecast is open to every act and outcome — (c)

- **Prose.** §5: "For the reference act the conventions $e_{k,i}(d)=0$ and
  $\widehat N_k(d)=0$ replace the ratio." §6 proof: "Where $f_k(d)$ is set to $0$ and
  $Y_k=0$ whenever $a_k=d$".
- **Lean.** `CD.Priced.f_eq` (CD 966):
  `(∀ k, 0 < π a k → f a k = clip (ζ a k / π a k)) ∨ (∀ k, act k = a → f a k = Y k)`, for
  every act `a`, in every `Priced` (loss, pay, violations).
- **Gap.** Two things. (i) The prose attributes the second branch to the reference act
  with forecast `0` and outcome `0`. The Lean offers it to any act and any outcome,
  including pay: a `Setting` whose "forecast" of every act is its realised outcome is
  admissible, and the selection lemma is then an identity. This makes the Lean theorems
  more general, so the prose claims follow; the cost is that the hypothesis package can be
  inhabited without any price doing work. The shipped inhabitants (`harm`, `Example.twoArm`)
  use the first branch. (ii) The Lean never requires `D i k = 0` or `N k = 0` when
  `act k = d` (§2: "Under the reference act every $D_i$ is $0$"; §5: "$N_k=0$ when
  $a_k=d$"). `e_ref` and `Nhat_ref` fix the forecast at `0`; consistency with the outcome
  comes only through `f_eq`, either as the second branch or as a ratio that is `0` wherever
  $\pi^d>0$.
- **Prose change.** In §5, one sentence: "In the Lean a forecast is either the clipped
  ratio or agrees with the outcome whenever its act is taken; the second form is used here
  only for the reference act, where both are $0$."

### 4. The necessity examples are arithmetic tables — (d)

- **Prose and Lean.**
  - §5 `CD.Necessity.pay_range` (CD 1567): "every joint price equal to its realised
    quantity … every calibration residual is $0$, and Claims 1 to 3 below would each need
    $\tfrac12\le0$".
  - §8 `CD.Necessity.selection_bias` (CD 1544): "her loss rises by $1$ at every decision".
  - §10 `RM.Necessity.excl_needed` (RM 1093): "Exact prices give $y=1$, $y^\circ=0$; the
    measured contrast tends to $1$".
  - §10 item 2 `RM.Necessity.pooled` (RM 1063): "two types of decision alternating … the
    measured contrast is $0$ … A test separating the types finds the error".
  - §10 item 4 `RM.Necessity.comparator` (RM 1122).
- **Gap.** None builds a `Setting`, `Priced` or `TwoArm` with a field dropped, and none
  mentions `Calibrated`, `Balanced`, a sequence of decisions or a limit. Each is a
  conjunction of evaluations of small functions on `Bool`, some conjuncts being literal
  arithmetic not tied to any definition: `¬ ((1/2 : ℝ) * 1 ≤ 0 / 1)` in `pay_range`;
  `(2/1 * (1/2 * (1/2)) − 2/1 * (1/2 * (1/2)) : ℝ) = 0` as the "measured contrast" in
  `pooled`; `(1/2)/(1/2) − 0/(1/2) ≠ 0` in `excl_needed`. Specifically not established:
  that calibration residuals are `0` (`pay_range`); the failure of Claim 2 (`pay_range`
  has two negations, for Claims 1 and 3); that the two states or types recur with equal
  frequency; "tends to" (`excl_needed`); that a separating test finds the error
  (`pooled`); and in `comparator` the three loss sequences are definitions, not derived
  from the competence dynamics the prose describes.
- **Prose change.** At each pointer say "(the figures, as a finite table: `…`)". In §5
  replace "every calibration residual is $0$, and Claims 1 to 3 below would each need
  $\tfrac12\le0$" with wording that marks which part the table checks: the two scores, the
  strict maximiser, and the two inequalities of Claims 1 and 3 failing.

### 5. `ED.Menu` does not take "any family" — (b)

- **Prose.** §4: "they do not depend on the form of the quantities (`ED.Menu` takes any
  family $q_i(a)$ and charges $(q_i(a)-q_i(d))_+$)."
- **Lean.** `ED.Menu.q_nonneg : ∀ i a, 0 ≤ q i a` (ED 96–111); `theorem1` (ED 165),
  `theorem1_VH` (ED 264).
- **Gap.** `Menu` requires `q ≥ 0`. The loss-change forecasts of §2 take values in
  `[−1, 1]` with `e_i(d) = 0`, so `q := e` is not a `Menu`. A shift (`q := e + 1`) repairs
  it and leaves the charge unchanged, but no declaration does this, and the only link from
  the loss-change family to `Menu` is `CD.LossChange.degrades_iff`, which holds under
  `NonRandom` and `h = E X`, `u = E U`. For the random case Theorem 1 is covered in
  substance by `CD.Setting.claim1`, not by `ED.Menu.theorem1`.
- **Prose change.** "`ED.Menu` takes any non-negative family $q_i(a)$; a forecast change
  $e_i\in[-1,1]$ enters as $q_i=e_i+1$, which leaves the charge unchanged. No declaration
  makes that instance; for the loss-change form the one-decision bound is Claim 1."

### 6. Claim 1 "by his forecasts" carries the whole calibration package — (b)

- **Prose.** §7: "**Claim 1 (each decision, by his forecasts)** (`CD.Setting.claim1`,
  `claim1_ref`)". §14: "Where it does not resolve … Theorems 1 and 2 and Claim 1, which
  are by his forecasts, hold with it in the family".
- **Lean.** `CD.Setting.claim1` (CD 1178), `claim1_ref` (CD 1188); `CD.Setting` (CD 1096).
- **Gap.** `claim1` takes a `Setting`, whose fields include, for every index `i`, a
  realised sequence `D i` with `|D i k| ≤ 1` and calibrated joint prices of it. The proof
  uses none of that, but the statement is only available where it exists. A quantity that
  never resolves has no `D`, so §14's "Claim 1 holds with it in the family" is not an
  instance of the cited declaration. (`ED.Menu.theorem1` does cover it: $(x_p-t_p)^2\ge0$.)
- **Prose change.** In §14: "Theorems 1 and 2 hold with it in the family (`ED.Menu`), and
  so does the argument of Claim 1; the Lean Claim 1 is stated in a setting where every
  quantity has a priced outcome."

### 7. Covariance terms vanish only with his estimate equal to the mean — (b)

- **Prose.** §2: "**Where her states under both acts are not random by his forecast** the
  covariance terms vanish … and likewise for $C$ and $C'$ (`CD.LossChange.dF_eq_increase`,
  `dR_eq_increase`, `dC_eq_increase`, `dC'_eq_increase`)."
- **Lean.** CD 1455, 1463, 1471, 1483.
- **Gap.** `dF_eq_increase` and `dR_eq_increase` each take `hX : E X_j = h_j`
  (resp. `hU`); `dC_eq_increase` takes `E U_o = u_o` for every option and a non-random
  choice under both acts. The bullet states only non-randomness; the mean condition
  appears one sentence earlier as the condition under which the last term is a covariance,
  not as a hypothesis of the bullet. Without it the last term is $-2(x-p_0)(\mathbb E X-h)$
  and does not vanish. In the other direction, `dC'_eq_increase` has no hypothesis at all.
- **Prose change.** "Where her states under both acts are not random by his forecast and
  his estimates are the means ($h_j=\mathbb EX_j$, $u_o=\mathbb EU_o$) …; for $C'$ the
  identity holds with no condition."

### 8. Calibration is also asked of the "nothing changes" cells — (b)

- **Prose.** §10: "**(CAL$_0$), arm by arm.** The prices $\pi^{a,b}$ and $\zeta^{a,b}$ of
  each (intended act, arm) cell meet ordinary calibration", with $b\in\{0,1\}$.
- **Lean.** `RM.TwoArm.prices`, `loss` (RM 647, 649), indexed by `A × Arm` with
  `Arm = off | zero | one`.
- **Gap.** The structure asks prices in range, calibration and closure for the `off` cells
  as well. `m1_identity` and `m1` use only the `zero` and `one` cells. An extra hypothesis
  the prose does not state; (RAND) is correctly restricted to `b ≠ off`.
- **Prose change.** "…of each (intended act, draw) cell, the draw being arm 0, arm 1 or
  neither".

### 9. The comparator's window is not the spell of §10 — (c)

- **Prose.** §10: "$Y_k$ is her loss … over the spell $k,\dots,k+H$". Item 4: "the quantity
  is her loss over the next $H$ decisions … the act gives losses $(1,\dots,1)$ and the
  reference act $(0,1,\dots,1)$: the act is charged $1$ of $H$".
- **Lean.** `RM.Necessity.comparator` (RM 1122): sums over `range H`, with `0 < H`.
- **Gap.** The table has `H` entries, the decisions `k+1,…,k+H`. The spell of §10 has
  `H + 1`, starting at `k`, where by the example's own dynamics her loss is `0` under
  either act; on that window the figures are `1` of `H+1` and `H` of `H+1`. The Lean
  matches item 4 and not the protocol's `Y`.
- **Prose change.** In item 4: "over the $H$ decisions after $k$ (the spell less its first
  decision, at which her loss is $0$ under either act)".

### 10. Claim 2's convergence is one-sided in the cited declaration — (c)

- **Prose.** §7: "**Claim 2** … (`CD.Setting.feedback`, `claim2`, `claim2_pay`) …
  $\frac1K\sum_{k<K}(\widehat S_k(a_k)-S_k)\to0$".
- **Lean.** `CD.Setting.feedback` (CD 1233) is `FeedbackWithin 0`, that is
  `LimsupLE excess 0` (ED 674): the limsup is at most `0`. The two-sided statement is
  `CD.Setting.score_residual` (CD 1220), a `SmallO`, which the prose does not name.
- **Gap.** The convergence is proved, under another name.
- **Prose change.** Add `score_residual` to the pointer list, or write "$\limsup\le0$
  (`feedback`); the limit is $0$ (`score_residual`)".

### 11. `harm_bought` does not state that the claims hold — (d)

- **Prose.** §8: "**The score prices harm and he can buy it** (`CD.Necessity.harm_bought`)
  … every residual is $0$, and Claims 1 to 4 hold."
- **Lean.** `harm_bought` (CD 1734): `Maximises`, the two scores, exactness of the loss
  and pay forecasts at the act taken, `D = 1`. Claims 2 to 4 on `harm` are
  `CD.Necessity.claims_instance` (CD 1751), for the constant test `1` and `δ = 1` only;
  Claim 1 on `harm` is not stated.
- **Gap.** Wrong pointer for the last clause, and narrower: one test, one `δ`. Also not in
  Lean: "Under the reference act she takes an option worth $1$; his act makes her take one
  worth $0$" (`D` is the constant `1`, with no options), and "A larger weight limits what
  his pay buys".
- **Prose change.** "…and Claims 2 to 4 hold along the constant test, with $\delta=1$
  (`claims_instance`)".

### 12. The inhabitants do not exercise calibration on an admissible test class — (d)

The statement does not name the inhabitants; `VERIFICATION.md` and the Lean headers do.
Recorded because the hypothesis packages of §§5 to 10 rest on them.

- **`CD.Necessity.harm`** (CD 1687), with `claims_instance` and `RM.ref_instance`
  (RM 508). It satisfies every field through the first branch of `f_eq`. It is degenerate
  in three ways. (i) Every price is the realised quantity (`π = ind harmAct`,
  `ζ = ind · y`), so calibration is `calibrated_self`: `x − y = 0`. (ii) The test class is
  `allTests` (CD 1642), every `[0, 1]`-valued sequence, which contains what §5 says are not
  tests: the indicator of the act taken and the indicator of $\{e\le0\}$. (iii) The
  conclusions hold pointwise without calibration: $w D-V/\rho=-1/(2\rho)<0$ for Claim 3,
  and `1 − ramp 1 1 = 0`, so the Claim 4 sum is identically `0`. The package is inhabited;
  no `Setting` inhabitant has an inexact price.
- **`RM.Example.twoArm`** (RM 971), with `twoArm_instance`. Prices are inexact and the
  bound is not pointwise (contrast `3/2` and `−1/2`, charge `1/2`). Its limits: the test
  class is the constant sequences only; prices are constant; one intended act at every
  decision; `η = 1` with deterministically alternating arms, so (RAND) holds by
  cancellation and the `off` arm never occurs; (EXCL) holds as `0 = 0` on a reference cell
  whose price is `0`.
- **Prose change.** None needed in STATEMENT.md. If §12 or §13 is to say the packages are
  inhabited, say by what: exact prices on the class of all bounded sequences for sections
  5 to 9, and constant inexact prices on constant tests for section 10.

### 13. Claim 3's middle term has no declaration — (d)

- **Prose.** §7: "$\sum u_kw_iD_{k,i}\le\sum u_kw_i(e_{k,i})_++o(U_K)\le
  \frac1\rho\sum u_kV_k+o(U_K)$ … The same holds with $\sum_iw_iD_{k,i}$ and $W_k$"; then
  the chain of two limsups. Same shape in §10 for Claim M1.
- **Lean.** `CD.Setting.claim3` (CD 1296): `LeO (Σ u·(w i·D i − V/ρ)) (psum u) 0`.
  `claim3_limsup` (CD 1321): limsup of the ratio `≤ 1/ρ`. `claim3_sum` (CD 1327).
  `RM.TwoArm.m1` (RM 734), `m1_limsup` (RM 757).
- **Gap.** The outer inequality is proved as one bound on the difference, which implies
  the chain of limsups. The intermediate bound by $\sum u\,w_i(e)_+$ (and by $\sum uW_k$ in
  the summed form) is not a declaration, and neither is the inequality between the two
  limsups as such. Both follow from what is there.
- **Prose change.** "(in the Lean, the outer inequality as one bound on
  $\sum u_k(w_iD_{k,i}-V_k/\rho)$, and the bound $1/\rho$ on the ratio)".

### 14. Two smaller pointer gaps — (d)

- §2, `CD.Necessity.learning` (CD 1607): the declaration is the fact case. "The same for
  a rating: … gives $-\tfrac14$, where the non-random formula … would give $+\tfrac14$"
  has no declaration (`learn` has `r = 0`). *Prose change:* move the pointer so it
  visibly covers the fact only, or mark the rating case as arithmetic.
- §15 table, `CS.Instances.offer_mistaken` (CS 188): "second, which she rates at $3$" —
  no rating in the declaration. `CS.Instances.forced` (CS 177) gets "no rating in error"
  from the hypothesis `r = w2 2 1`, so that conjunct is a restatement of its hypothesis.
  *Prose change:* none needed beyond not citing the rating to Lean.

### 15. Passages with no Lean declaration that read as established — (e)

The preamble says "the declaration standing for each result is named beside it", so a
result with none beside it has none. Only the sharp version (§7) says "it is not in Lean".
The following do not:

1. §5, "**Under a discontinuous rule of choosing, (CAL$_0$) is met only by prices that
   hover**": summability of $|\pi-\tfrac12|$, frequency $\to\tfrac12$, failure of the
   constant and the alternating price, existence by fresh fair signs. The CD header lists
   the existence part as not formalised; the necessity part is not in Lean either.
2. §6, "**Acts he does not take**": $\sum u\,\pi^a=o(U_K)$ and $\sum u\,|\zeta^a|=o(U_K)$.
   The second is inside the proof of `selection_act` and is not a declaration.
3. §6, "The argument does not reach the sharp indicator".
4. §7 Claim 4, the example "$\delta=1$ and $e=D=\tfrac12$".
5. §8, last sentence of the first bullet: "Prices calibrated along a test that separates
   the two states … give $f(a)=1$".
6. §9, the example for condition 5, and "Prices indexed by acts and calibrated act by act
   do not give the cells' calibration unless …" (a claim in both directions; neither is a
   declaration).
7. §9, "**Zero charge needs no forecast rise on every listed quantity**" (arithmetic).
8. §10, items 3, 5 and 6 (the flag example; the share $\eta(H+1)/(1+\eta H)$; the audit
   raising her risk), the two qualifications of item 4, and "An independent draw of the
   stated probabilities meets (RAND) almost surely for a countable family".
9. §11, the example after the table; §12 items 6, 10, 11.
10. §14: $\mathbb E[(x-T)^2]=(x-t)^2+\operatorname{Var}(T)$; the two unit-weight
    examples. Also `distance_error_part` uses $T=\pm2$, outside the $[0,1]$ scale §14
    declares (the prose says "on the scale of the review's example").
11. §15: "With worths in $[0,1]$, $M\in[0,1]$ and $I\in[-1,1]$" (only `0 ≤ M` is in
    Lean); "So Claim M1 applies to each … and Claim 3 applies to the shortfall" (the CS
    header: no link to a `Setting` or `TwoArm` is established); the two conventions
    examples; the exaggerated threat; the exhaustion case; the one-option case.

- **Prose change.** One sentence in the preamble: "A numerical example or remark with no
  declaration beside it is not in Lean." Items 1, 2 and 6 are mathematical claims and not
  arithmetic; mark each "not in Lean" where it stands.

## Categories with nothing found

No Lean statement was found to be stronger in its conclusion than its proof could
support (not audited), and no prose claim was found that a Lean declaration contradicts.
On the specific points asked:

- **Quantifier order and index ranges.** Partial sums are over `k < K` throughout
  (`psum`, `range K`), as in the prose. `Diverges` is "exceeds every bound eventually",
  equal to $\sum=\infty$ for the non-negative sequences it is used on. `SmallO` and `LeO`
  are the prose's $o(\cdot)$ and limsup in product form; `LeO.limsupLE` converts to the
  ratio. The only range mismatch is finding 9.
- **What "calibrated" quantifies over.** `Calibrated T x y` is over every `q` with `T q`
  and `Diverges q`. `T` is a parameter: any class with values in `[0, 1]`, containing the
  constant `1` (in `Setting`; not required in `TwoArm`), and closed, for each act and each
  outcome, under multiplication by every globally Lipschitz `[0, 1]`-valued function of
  that pair's two prices. Computability, continuity in the prices and "fixed from
  information available then" are not represented, which the CD header says. The claims
  are for tests in `T`.
- **Selection for an arbitrary sequence of acts.** Yes: `act : ℕ → A` is unconstrained in
  `selection` and `selection_soft`.
- **Net change, ratio of sums.** Claims 3, 4 and M1 are about signed sums normalised by
  `psum u`, the class's total weight, as the prose says. No positive part of `D` appears.

## Declarations checked and found faithful

CD
- `Calibrated.dominated` (356): §5 consequence, with the bounded-residual condition the prose mentions.
- `selection_act` (790): §6 lemma, one act; stated for a test `v ≤ u`, which contains the prose case.
- `Priced.selection_act` (983): the same on a `Priced`, reference convention included.
- `selection` (1001): §6 lemma, chosen act, normalised by the test's total weight.
- `selection_soft` (1079): §6, through a Lipschitz `[0, 1]`-valued function of the forecast.
- `Setting.claim1` (1178), `claim1_ref` (1188): §7 Claim 1 (see finding 6 for the setting).
- `Setting.claim2` (1250): limsup of the average of `ρW + λN` at most `1`; `W` is the forecast index, as §7 says.
- `Setting.claim2_pay` (1255): limsup of the average of `ρW + λN − V` at most `0`.
- `Setting.claim3` (1296), `claim3_limsup` (1321), `claim3_sum` (1327): §7 Claim 3 (see finding 13 for the middle term).
- `Setting.claim4` (1362): §7 Claim 4, bound `δ/4`, denominator the class's weight.
- `LossChange.dF_eq` (1426), `dR_eq` (1433): §2 identities, no hypothesis.
- `LossChange.dC'_eq_increase` (1483): no hypothesis.
- `Necessity.learning` (1607): fact case of §2, figures `+1/4` and `−1/4`.
- `Necessity.cancellation` (1627): §3, figures `−1/4`, `3/4`, `0`, `3/16`, charge `0`.

RM
- `RefSetting.claim1` (221), `claim1_ref` (229): §9 Claim 1; the Lean also carries `λN̂` and `V̂ ≤ 1`.
- `RefSetting.feedback` (243), `claim2` (246), `claim2_pay` (250), `claim3` (256), `claim3_limsup` (266), `claim3_sum` (272), `claim4` (283): the CD claims on the relabelled setting, for the `H = 0` data shape (finding 2).
- `RefSetting.ofSetting` (434), `ofSetting_Shat` (489): §9, the fixed reference act as the instance, same scores.
- `Balanced` (546), `TwoArm.rand` (659): §10 (RAND) in the form the proof uses, as the prose says.
- `TwoArm.excl` (662): §10 (EXCL), equality of the two forecasts at the reference act.
- `TwoArm.p1` (700): §9/§10 Claim 1 against the reference act, no violations term.
- `TwoArm.m1_identity` (725): §10 identity; does not use (EXCL), as the prose says.
- `TwoArm.m1` (734), `m1_limsup` (757): §10 bound (see finding 13).

CS
- `split_identity` (79), `shortfall_nonneg` (75): §15 identity, option types that may differ.
- `Instances.lie` (113), `threat` (123), `bluff` (132), `offer_taken` (142), `both` (154), `removed` (167), `forced` (177), `offer_mistaken` (188): every figure of the §15 table matches, `M(s) = 0` in each; the row labels are labels.
- `Appraisal.distance_error_part` (212): §14 figures `1 → 0` and `1 → 4`.

ED (read for definitions, not audited)
- `Menu.theorem1` (165), `theorem1_VH` (264): §4 Theorem 1 as stated, for a `Menu` (finding 5); the tie-breaking clause is not part of either.
- `Sequence.theorem2` (709): §4 Theorem 2 as stated.
