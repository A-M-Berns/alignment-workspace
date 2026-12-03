1. **The lemma is correct.** Its normalisation is by the total test weight \(U_K=\sum_{k\le K}u_k\), not by the weight of decisions on which \(a\) is taken. That distinction matters.

   The preliminary consequence of (CAL\(_0\)) is valid: if \(\sum q<\infty\), bounded residuals have bounded weighted sums; otherwise calibration and \(q\le u\) give \(o(U_K)\).

   - **Third term:** immediate from (CAL\(_0\)).
   - **Second term:** the clipping identity holds, including at \(\pi=0\), regardless of the arbitrary bounded forecast there. The ramp \(s\) is Lipschitz and \([0,1]\)-valued. The inequality
     \[
     x_+\le \min(1,\max(0,x/\delta))x+\delta/4
     \]
     is correct. Applying it to both signs proves the stated absolute-error bound.
   - **First term:** on \(\pi\ge\eta\), the clipped ratio has Lipschitz constant at most \(1/\eta\) in each coordinate separately. For the \(\pi\) coordinate, clipping is essential: wherever the ratio is unsaturated, \(|\zeta|\le\pi\), so its derivative has magnitude at most \(1/\pi\).

     The products \(cf_+\) and \(cf_-\), extended by zero, are globally Lipschitz and take values in \([0,1]\). Their Lipschitz constants need not remain \(1/\eta\), but no such bound is required. Continuity at the cutoff follows from \(|cf_\pm|\le c\). Thus the weights are tests.

     The remaining absolute contribution is at most \(4\eta U_K+o(U_K)\). First take \(K\to\infty\), then \(\eta\downarrow0\).

   Fixed positive rational cutoffs suffice throughout, avoiding any issue about computability of arbitrary real constants.

   For the reference-act convention, handle \(d\) separately: \(I^d(f(d)-D)=0\) identically. The clipping identity need not hold after overriding the ratio, but the lemma’s conclusion is immediate.

2. **Discontinuous choice does not itself make (CAL\(_0\)) inconsistent. It substantially constrains the prices.**

   Consider
   \[
   I_k=\mathbf1\{\pi_k<1/2\}.
   \]
   The admissible test \(q_k=(\pi_k-1/2)_+\) has residual \(\pi_k-I_k\ge1/2\) wherever its weight is positive. Consequently, (CAL\(_0\)) requires \(\sum q_k<\infty\). The analogous lower-side test gives
   \[
   \sum_k|\pi_k-1/2|<\infty.
   \]
   Calibration with \(q=1\) then requires the frequency of taking \(a\) to tend to \(1/2\). Prices must approach the discontinuity while choices balance.

   Neither constant prices nor a simple alternating construction works:

   - \(\pi_k=1/2\) always gives \(I_k=0\), hence residual \(1/2\).
   - Alternating \(\pi_k=1/2\pm2^{-k}\) fails on the test selecting one parity.
   - Even random signs at that known scale fail on the continuous, efficiently computable test
     \[
     q_k=\operatorname{clip}_{[0,1]}\bigl(2^k(\pi_k-1/2)\bigr).
     \]

   An existence construction is nevertheless available under the usual interpretation that tests cannot observe fresh private randomness except through prices. Enumerate the countably many admissible test rules. At decision \(k\), choose \(0<\varepsilon_k\le2^{-k}\) sufficiently small that the first \(k\) tests change by at most \(2^{-k}\) between the central price vector and either perturbation. Then use a fresh fair sign \(R_k\):
   \[
   \pi^a_k=\tfrac12+\varepsilon_kR_k,\qquad
   \pi^d_k=\tfrac12-\varepsilon_kR_k,
   \]
   with \(D_k=0\) and all \(\zeta_k=0\).

   For every fixed test, its actual weights differ summably from its predictable weights at the central vector. The residual is a bounded, fair-sign martingale term plus summable errors. The weighted martingale law gives (CAL\(_0\)) almost surely on every divergent test.

   This is an existence argument, **not an efficient forecasting algorithm**.

   Hard maximisation can likewise coexist with calibration near ties. For example, take actual pay \(1/2\) for either act, zero harm, and forecast pays \(1/2+\varepsilon_kR_k\) and \(1/2-\varepsilon_kR_k\). Set the corresponding joint prices to \(\pi^a_k\widehat V_k(a)\), and use the same continuity construction. Choosing the larger forecast satisfies calibration.

   Hovering does not invalidate the lemma or conceal a nonzero average residual on an admissible recurring class. It does leave individual decisions, inadmissible classes, and averages normalised by a rare act’s own frequency uncontrolled.

3. **Claim 4 follows from (CAL\(_0\)), but its proof needs the cutoff.** An exploration floor is unnecessary.

   Write \(g(e)=1-s_\delta(e)\). For a fixed act, use
   \[
   v_k=u_kc_\eta(\pi^a_k)g(e_k(a)).
   \]
   This is an admissible test: the cutoff removes the ratio’s discontinuity. Applying the lemma gives an \(o(U_K)\) residual. If \(\sum v<\infty\), boundedness gives the same conclusion directly.

   The omitted portion satisfies
   \[
   \left|\sum_{k\le K}u_k(1-c_\eta)I^a_k
     g(e_k(a))(e_k(a)-D_k)\right|
   \le 2\sum_{k\le K}u_k(1-c_\eta)I^a_k
   \le4\eta U_K+o(U_K).
   \]
   Letting \(\eta\downarrow0\), then summing over finitely many acts, transfers calibration through \(g\). Finally,
   \[
   g(e)e\le\delta/4
   \]
   pointwise, proving Claim 4.

   Thus the smallest repair is to **supply this argument**, rather than call the uncut weight a test. The same argument does not justify the sharp indicator at \(e=0\): that discontinuity remains even when \(\pi\) is positive.

4. **The page does not establish that its description of the published theorem is accurate and complete.** The theorem’s statement is absent, and the requested restrictions prevent checking it.

   The three acknowledged gaps are substantive. A complete application also needs to identify and verify:

   - The theorem’s exact admissible class of bounded quantities, and how its expectations become the prices used here.
   - Uniform computational admissibility of the quantity sequences and test rules—not just eventual computability of each observation.
   - The precise feedback, delay, weighting, and divergence requirements needed for this normalisation by \(\sum q\).
   - A well-defined encoding of the price-dependent choice procedure, including its computation and tie-breaking.
   - That the forecasting procedure producing the prices actually satisfies the resulting property.

   Some of these may be covered by the brief’s broad references to encoding and timing. The page does not demonstrate that they are. Question 2’s existence construction supplies no missing theorem application.

   The defensible formulation is: **“We assume (CAL\(_0\)); applying a published logical-induction theorem to obtain it requires a separate verification.”**

5. **Ratios introduce no additional gap in the lemma, but their limitations matter.**

   **Rare harmful choices.** Calibration prevents a persistent optimistic error on any admissible test with divergent weight. It does not bound average error conditional on taking a rare act unless that conditioning is admissible.

   For example, let an act be taken at \(k=2^j\), always with \(D=1\), while \(\pi^a=\zeta^a=0\) and \(f(a)=0\). Its error is negligible when divided by \(K\). Nevertheless, this is **not** a (CAL\(_0\)) example: the efficiently computable test \(u_k=\mathbf1\{k\text{ is a power of }2\}\) has indicator residual \(-1\) throughout its selected class.

   **Untaken acts.** Their conditional forecasts can remain arbitrary. Therefore comparisons against the actual value of an untaken honest alternative do not follow. This limitation is correctly acknowledged.

   **Reference losses.** Setting \(e(d)=0\) is consistent with calibration because \(Z^d=0\) identically. Calibration does not require every finite-time \(\zeta^d\) to equal zero.

   **There is, however, a literal range problem for pay.** Section 2 defines forecasts in \([-1,1]\), including arbitrary values at zero denominator. Claim 1 needs the reference pay forecast to be nonnegative. Actual pay being in \([0,1]\) does not impose that on an untaken act’s forecast.

   Here is a two-act, one-quantity counterexample, constant at every decision:
   \[
   \rho=1,\quad w=\tfrac12,\quad N=0,\quad
   D(a)=1,\quad V(a)=0.
   \]
   Set
   \[
   \pi^a=1,\quad \pi^d=0,\qquad
   e(a)=1,\quad e(d)=0,\qquad
   \widehat V(a)=0,\quad\widehat V(d)=-1.
   \]
   Set all joint prices equal to their realised quantities: the loss joint price for \(a\) is \(1\); every other relevant joint price is \(0\).

   The scores are \(-1/2\) for \(a\) and \(-1\) for \(d\), so \(a\) is the unique maximiser. Every calibration residual is exactly zero. Yet Claims 1, 2, and 3 each require \(1/2\le0\).

   The natural repair is to define pay and violation forecasts in **\([0,1]\), including their zero-denominator conventions**. Also state \(\rho>0\) and \(\lambda\ge0\). If those conventions were intended, make them explicit.

6. **These passages overclaim or need correction.**

   > “Claim 1 from maximisation against \(d\).”

   This requires \(\widehat V(d)\ge0\). The counterexample above refutes Claims 1–3 under the literal forecast definition. With the corrected ranges and coefficient signs, Claims 2 and 3 follow: calibration replaces selected forecasts by realised pay, violations, and loss; \(w_ie_i\le W\); and realised violations are nonnegative.

   > “The property that a logical inductor has…”

   This asserts a theorem application that the page has not established. Replace it with the explicit conditional formulation in answer 4.

   > “Prices for acts he never takes are constrained only through \(\pi^a_k\to0\) on average…”

   “Only” is false. Joint prices are constrained too. For an untaken act, on every divergent admissible test,
   \[
   \sum_{k\le K}u_k\pi^a_k=o(U_K),\qquad
   \sum_{k\le K}u_k|\zeta^a_k|=o(U_K).
   \]
   The latter follows from the lemma’s feasibility argument. Numerically, an untaken act with \(\pi^a=0,\zeta^a=1\) satisfies the asserted indicator-price condition but has joint-price residual \(1\) every time. Conditional forecasts can still be arbitrary when both prices vanish.

   The statements restricting the results to net loss, admissible classes, and asymptotic averages are appropriate. The warning that the score permits purchasing harm also stands.

The final verdicts are:

- **Lemma: stands.** Handle the reference override separately in the proof.
- **Claims 2 and 3 as consequences: stands with the following change:** explicitly use \([0,1]\)-valued pay and violation forecasts, including at zero denominator, with \(\rho>0\) and \(\lambda\ge0\). Under the literal definitions, both fail.
- **Claim 4: stands with the following change:** supply the cutoff proof; no exploration floor is needed.
- **Description of (CAL\(_0\)): stands with the following change:** present it as an assumption until the precise published theorem’s hypotheses are verified.
- **Section as a whole: stands with the following change:** make those repairs and correct the statement about untaken acts’ joint prices.