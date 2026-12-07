The causal market construction is sound. I would not yet give **Document 1 as a whole** an unqualified “no hole” verdict: the family table overstates its sufficient computational conditions, and the corollary needs stronger, explicit execution and record hypotheses. **Document 2’s probability proofs are sound. Document 3’s passage to the unending horizon is sound**, with a small effectiveness qualification needed in its candidate-set computability claim.

I read only BRIEF.md. I recognise the market-maker, budgeter and trading-firm architecture from §5 of *Logical Induction*, but cannot confirm the exact numbering or wording of the cited results. Nor can I verify declarations hidden by `[ref]`. Below I distinguish arguments supplied in the text from claims about those declarations.

| Document | Verdict |
|---|---|
| 1 | Theorem E1′(a) has a convincing, self-contained proof. Part (b) needs an explicit well-formed schedule convention. Proposition 4’s described construction works under its intended structural assumptions. The family-table sufficient condition and the corollary need repairs. |
| 2 | No hole found in the stated probability theorems. The application to the library remains conditional on the claimed identifications and execution implication. |
| 3 | No hole found in Theorem O or the noncomputability arguments, assuming the finite results have the stated hypotheses. The candidate-set computability assertion needs an **effective** zero-likelihood convention. |

**The core existence proof in Document 1 works.** Its important achievement is the order of quantifiers:
\[
\exists\text{ a total computable }\Lambda\quad
\forall D\quad\forall k.
\]
The proof does not construct a different market after choosing a completed record, and does not give a trader access to future stages. Freezing the realised traders after constructing a run is legitimate: it is used to prove non-exploitation along that run, not to compute the market.

The individual checks are as follows.

- **Conventions (C).** These give an effective, countable class of causal machines. Unary day input, clocks, charged oracle responses, syntactic validation and the empty-strategy fallback suffice. A market simulation can answer membership queries by scanning the finite input and price queries by evaluating a finite belief-state encoding. The market itself needs no polynomial running-time bound.

  Charging for the written answer matters: an earlier rational price can have enormous encoded length. Proposition 4 avoids that issue by making no price queries.

  Tree encoding also matters. The assertion about polynomially intertranslatable encodings is reasonable; it does not establish equivalence with an arbitrary sharing or compressed encoding. The document appropriately leaves the library encoding unchecked.

- **Lemma B.** The first-violation argument is correct and removes the earlier circularity.

  Before \(\tau\), all raw plausible holdings are strictly greater than \(-b\). Nesting therefore makes every denominator used at the next day positive. The strict inequality for the new raw holdings forces the multiplier to be \(1\).

  At \(\tau\), the multiplier limits every possible loss to the available buffer. Afterwards, trading stops, and nesting preserves the bound on the frozen holdings.

  There is one short justification worth inserting: the claim
  \(\lambda_\tau\in(0,1]\), rather than merely \([0,1]\), uses finite support. The multiplier is a minimum of finitely many positive numbers, because the stage and holdings involve finitely many atoms. The following finite-scan paragraph supplies this fact, so this is not a substantive hole.

  Part 4 is correct: choose \(b\) with \(-b\) strictly below a lower bound for all plausible raw values. Then no first violation occurs, and every multiplier is \(1\).

- **Lemma 2.** Correct. It concerns already acquired holdings under continuations preserving the prefix. It neither requires nor asserts agreement between runs with different past prices or trades.

- **The finite firm.** Correct, provided “least integer above” means **strictly above**:
  \[
  C_n=1+\left\lfloor\max_{k\le n}\sum_{i\le n}\|S_i^k\|\right\rfloor.
  \]
  For every \(b\ge C_n\), the raw holdings remain strictly above \(-b\), uniformly over the current-price cube. Hence the budget multiplier is \(1\). The tail calculation is right:
  \[
  \sum_{b>C_n}2^{-k-b}=2^{-k-C_n}.
  \]
  Thus (F) really is the infinite budget mixture represented by a finite expression.

- **Lemma P.** Correct. At a fixed point of the clipped map, a positive coefficient forces its coordinate to \(1\), and a negative coefficient forces it to \(0\). Every summand is consequently nonpositive for every Boolean assignment on \(R\).

  These assignments need not respect logical relationships between sentences. That strengthens the resulting upper bound and causes no problem.

  Continuity and rational density give a rational point with \(g(v)<\epsilon\). Exact rational evaluation then makes the search effective. No computable modulus of continuity is needed: termination follows from existence of a successful rational point and exhaustive enumeration.

- **Lemma 1 and step (iv).** Correct. Recomputing a past observation gives precisely the strategy originally emitted on that observation. Budget multipliers therefore agree along the run.

  Absolute convergence in part (c) is justified by the finitely many pairs \((i,k)\), the bound \(0\le\lambda\le1\), and summability over \(b\).

  Removing finitely many initial trades changes all portfolio values by a uniform finite bound. A sufficiently large budget then leaves the gated exploiter unchanged. Every other budget account has its own uniform lower bound, whose weighted sum is finite:
  \[
  \sum_{k,b\ge1}2^{-k-b}b=2.
  \]
  Consequently an exploiting account would force the firm’s plausible values to be unbounded above, contradicting the uniform upper bound \(<1\).

  There is no cancellation problem hidden in this argument: the budget bounds are exactly what prevent the other accounts from cancelling an unbounded gain.

- **Computability of \(\Lambda\).** Correct. Induction on prefix length reduces each evaluation to finitely many clocked simulations, finite truth-table scans, exact rational calculations and a terminating rational search. Computability of the infinite sequence \(D\) is unnecessary.

The restriction to propositional formulas is doing real work here. It makes the finite scans effective. Nothing in this argument licenses replacing those scans with an undecidable first-order consistency test.

**Part (b) needs its schedule convention stated explicitly.** Once there is at most one episode per day and all rules use only earlier steps, the proposed induction proves existence and uniqueness. Arbitrary, noncomputable total rules are fine for this set-theoretic recursion.

But (D3), literally read, supplies “the schedule \((d_k)\)” without requiring it to be strictly increasing or even to assign distinct days. The later proofs assume that it is increasing. Repeated forecast days can make the six-step description ambiguous, especially when execution depends on earlier starts.

I would add:

> The forecast schedule is a strictly increasing sequence of positive integers. On a non-forecast day, steps 2–5 are omitted. Every generation rule is a total, single-valued function of the objects available at its specified step and its specified outside input.

Under that convention, part (b) follows exactly as written. No computability requirement on the schedule or environment is needed for this part.

**Proposition 4’s emitter solves the substantive truth-access problem.** The key improvement is (R4): the emitter is promised the actual literals of all designated atoms, rather than merely eventual truth, entailment, or some numerical data from which truth might not be recoverable.

For a relevant earlier episode, two membership queries per atom recover its assigned Boolean value. Evaluating the generated propositional formulas then recovers the required truth constants. No SAT procedure, evaluation of earlier prices, or evaluation of settled wealth is required.

The following structural facts must be part of the fixed family data:

1. The forecast days are strictly increasing.
2. The account spacing ensures that every earlier episode used in the wealth expression has reached its literal deadline.
3. The wealth recursion contains its preceding wealth expression once, multiplied by a factor built from the unit list.

The text asserts these facts in the proof, but their formal sources are obscured by `[ref]`. If they are not already included in the fixed family data, add them to the proposition.

For example, with lag \(L\), account spacing \(L+1\), and literal deadline \(d_{k'+L+1}\), the argument is
\[
k'<k,\qquad k'\equiv k\pmod{L+1}
\quad\Longrightarrow\quad
k'+L+1\le k.
\]
Thus all needed literals are present by \(d_k\). This is the precise causal inequality needed.

The rank argument is also right. Price leaves refer to \(d_{k''}\) with \(k''\le k\), so their rank is at most the current trading day. Current-day prices occur as symbolic feature leaves; they are not obtained through forbidden current-price queries.

The resource bounds close at the polynomial level:

- There are \(O(n(q(n)+1))\) relevant formula instances.
- Each has length at most \(p(n)\), hence at most \(p(n)\) atom occurrences.
- Each membership query has length \(O(p(n)+\log(n+1))\) and a constant-length answer.

Therefore total query cost is bounded by
\[
O\!\left(
n(q(n)+1)p(n)\bigl(p(n)+\log(n+1)\bigr)
\right).
\]

The wealth expression has \(O(1+nq(n))\) nodes. Copying it into each of \(O(q(n))\) final coefficients gives
\[
O\!\left(
q(n)(1+nq(n))
\bigl(p(n)+\log(q(n)+1)+\log(n+1)+|\varepsilon|+1\bigr)
+q(n)p(n)
\right)
\]
encoded output length. This is polynomial. In particular, repeated copies of wealth have been counted; they do not create exponential expansion under the described recursion.

I cannot independently verify the exact constants \(38\), \(90\), or the exact sentence count through the redactions. Those constants are unnecessary for the conclusion: uniform constant-size unit expressions and the stated recursion suffice.

There is one omitted computational step that is easily repaired. If the emitter needs an earlier forecast day \(d_{k'}\), (R1) directly supplies an inverse decoder, not a forward algorithm. With increasing days, it can recover all needed \(d_{k'}\le n\) by running the decoder on every day through \(n\). That costs polynomial time in \(n\). Add this preprocessing to the work bound.

Also, “write the list” in intermediate steps should mean constructing it on a work tape. Only the final strategy should be written to the output tape.

With those clarifications, I accept the proposition’s general emitter argument. The clock can be chosen independently of \(D\) and \(P\), including on inadmissible observations: the same bounded loops run, or the machine exits early.

**The sufficient condition beneath the family table is too weak.** This is a genuine gap in a stated application claim, although it does not invalidate Proposition 4.

The table discussion assumes that \(M_j\) is computable in time polynomial in \(d_j\), and that shifted meshes are polynomially bounded in the earlier trading day. For a shifted family trading at \(d_k\), this gives:

- a size bound on \(M_{k+s}\);
- an algorithm taking time polynomial in \(d_{k+s}\).

It does **not** give an algorithm taking time polynomial in \(d_k\).

If adjacent forecast days can grow faster than every polynomial, an algorithm allowed polynomial time in the later day may perform computations unavailable in polynomial time in the earlier day. A small output does not resolve this: even a single output bit can be expensive to compute.

I would replace that paragraph with:

> For each shift \(s\) used by a family, the mesh \(M_{k+s}\), the required rational parameters, and the relevant formulas must be computable from the family’s episode input in time polynomial in its trading day \(d_k\). Their encoded lengths and the mesh sizes must satisfy the corresponding polynomial bounds in \(d_k\).
>
> Alternatively, the stated algorithms with running time polynomial in \(d_{k+s}\) suffice if, for every used shift \(s\), there is a polynomial \(r_s\) such that \(d_{k+s}\le r_s(d_k)\).

The example \(d_k=3k\), \(M_k=k+1\), \(\eta_k=2^{-k}\) passes this repaired condition.

The first table row’s warning about normalised-score thresholds is correct. Thresholds of an unnormalised quantity on a particular grid, even together with a normaliser, need not determine thresholds of the normalised quantity on that grid. Designating and revealing the latter atoms directly avoids that problem.

**The corollary’s sure/almost-sure distinction is correct, but the listed hypotheses do not yet justify everything placed in its sure part.**

The probability quantifiers should be retained:

- Non-exploitation holds on every run.
- For each fixed measurable environment satisfying conditional coin fairness, balancing holds outside an environment-dependent null set, on the event of infinitely many selections.
- Finitely many coordinate statements hold together outside one null set.
- No common null set for every environment is asserted.
- No positive probability of infinitely many selections is asserted.

Two additional issues remain.

First, the semantic threshold conditions and numerical ranges are additional assumptions. They do not follow from (E-a), (E-b), and (E-c). A consistent record can, for example, declare an atom named “loss \(>1/2\)” true while the numerical loss is \(0\). Propositional consistency does not enforce the intended interpretation of an atom’s name.

The final “Together” paragraph recognises this by intersecting with the event that the record conditions hold. That is the right treatment. But the opening assertion that all rows of the sure-part table hold “along every such run” is too strong.

Second, **accuracy of the execution record does not impose the required execution protocol**. In (D3), the execution rule is an arbitrary total function. Condition (E-c) says that record literals agree with the actual proposal, selection, coin, execution and schedule. It does not explicitly require
\[
s_kC_k=1\quad\Longrightarrow\quad x_k=a_k.
\]
An execution rule could execute another slot on a sampled A-start and record that fact accurately.

Document 2 explicitly uses the missing implication when deriving divergence of the third count, the count of episodes where the proposal is executed. Its A-start and R-start balance theorem does not supply that implication.

Similarly, any required reference execution, stretch-consistency or eligibility laws must be imposed on the generation rules; they cannot be obtained solely from truthful recording. Because the corresponding field names are hidden, I cannot enumerate every such law required by the imported forecasting theorem.

I would replace the corollary’s hypothesis and conclusion structure with:

> Assume the hypotheses of Theorem E1′ and Proposition 4 for each family. Assume also that the generation rules satisfy the execution and schedule laws required by the forecasting theorem, including that every sampled A-start executes the proposal.
>
> Let \(G_{\rm rec}\) be the event that the additional numerical range and threshold-interpretation conditions hold.
>
> Along every run, the market and non-exploitation hypotheses hold. On \(G_{\rm rec}\), the additional record hypotheses hold.
>
> For each measurable environment satisfying (H2), there is a null set \(Z\) such that the balancing and required count-divergence hypotheses hold on
> \[
> \{N_n\to\infty\}\setminus Z.
> \]
> Consequently, assuming the stated correspondence with the imported theorem, its conclusions hold on
> \[
> G_{\rm rec}\cap\{N_n\to\infty\}\setminus Z.
> \]

If “agree with … the schedule” in (E-c) was intended to include all those execution laws, expand it to say so explicitly. The current wording does not reliably express that requirement.

Thus the field-by-field correspondence is **not yet the only remaining issue**. There is also the incorrect computational sufficient condition under the family table, and the corollary’s hypotheses need the repairs above. After those changes, the remaining external issue is the actual correspondence with the redacted declarations and their complete hypotheses.

**Document 2’s mathematical probability argument is correct.**

The larger filtration is the right repair. Earlier coins belong to \(\mathcal H_k\) whether or not they have reached the adviser’s revealed record. This makes the accumulated quantities adapted. Fairness is required relative to \(\mathcal F_k\), which already includes the current selection.

The individual proofs check out:

- In Lemma 1, orthogonality follows from adaptedness and the conditional mean-zero property.
- The first-crossing maximal inequality is valid. The cross term has expectation zero after multiplication by the bounded, \(\mathcal E_m\)-measurable first-crossing factor.
- The final Cauchy argument is valid even without choosing a subsequence with summable tail bounds. For each tolerance, the event that every possible anchor has a later deviation exceeding that tolerance has probability zero. Two sufficiently late terms are then close by the triangle inequality.
- Kronecker’s lemma is proved correctly, including the \(b_0/b_n\) boundary contribution.
- In Lemma 3,
  \[
  b_k=\max(1,N_{k+1})
  \]
  is known before the coin because selection has already occurred. The variance bound
  \[
  \sum_k \frac{s_k}{b_k^2}\le\sum_{m\ge1}m^{-2}
  \]
  is pathwise and handles arbitrarily sparse selections.
- Applying Kronecker pathwise with these random normalisers is legitimate on the event that they diverge.
- The algebra for the difference of sample averages is correct. It needs boundedness of \(T_n/N_n\), not convergence of that quantity.
- Proposition C’s telescoping bound is correct and actually yields
  \[
  \frac{N_{n+1}}{1+\sum_{k\le n}e_kp_k}\longrightarrow1
  \]
  on the divergence event.

No independence beyond the specified conditional hypotheses is being smuggled in. Adaptation to earlier outcomes, including unrevealed earlier coins, is allowed.

Theorem B does not need (H1). Proposition C does. The text correctly distinguishes them and correctly avoids claiming that infinitely many selections follow from fairness alone.

The library corollary remains conditional on the indicated identifications, including the execution implication discussed above. Its one-line comparison of counts is valid **when that implication is assumed**.

One wording correction: saying that a past-dependent bias is “the third” way the proof could break is not exhaustive. A fixed bias different from \(1/2\) also breaks it. Better:

> Conditional fairness is essential; any violation of (H2), including a constant non-half bias, can invalidate the conclusion.

**Document 3’s unending-horizon proof is correct under the stated finite-horizon inputs.**

The use of one protocol, one candidate map, one certificate and one budget across every horizon is essential and is now explicit.

In (O1), the transition weights sum to \(1\), so the finite-dimensional laws are projectively consistent. The extension theorem applies to the finite alphabet.

In (O2), the described recurrences give the cylinder-event interpretations by induction, including exclusion at time \(0\). I can verify that induction from the recurrences stated in BRIEF.md; I cannot verify that the hidden library definitions actually have those recurrences.

In (O3), both events increase. Re-entry into the candidate set does not undo the event “has been excluded at some earlier time.”

Theorem O then follows directly:
\[
\Pr_\mu(E_\infty)
=\sup_n\Pr_\mu(E_n)
\le U_\mu([])+\Lambda+\Pr_\mu(X_\infty).
\]
Likewise, uniform finite-horizon bounds
\(\Pr_\mu(X_n)\le\delta\) give
\(\Pr_\mu(X_\infty)\le\delta\).

There is no horizon union-bound loss. Neither independence nor a limit theorem for the potential is needed.

The computability section is substantially repaired:

- Effectively supplied rational kernel values permit exact finite likelihood calculations.
- Rational-valuedness alone does not imply computability.
- Eventual reference-policy risk is generally only lower semicomputable.
- Starting a process from a specified record is the correct definition even at records of probability zero.
- Computable real quantities do not, by themselves, give a decidable non-strict budget comparison.
- An effective finite-state representation of the entire reference process and target event gives rational reachability probabilities.

There is one missing qualification in item 1. A posterior convention at zero mixture likelihood must be **effective**, not merely declared. An arbitrary declared function on impossible records could encode an undecidable set.

I would replace that clause with:

> At records of zero mixture likelihood, the posterior is specified by a uniformly computable rational-valued convention—for example, returning the fixed rational prior.

This matters because the claim is an algorithm that computes the candidate set at each input record, not merely almost surely along one process. Taken literally with an arbitrary declared convention, the existing computational sufficiency statement has a small hole.

The least-potential statement would also benefit from a short argument identifying why it is *least*. Let
\[
v_n(p)=\Pr_{\rm ref,p}(E\text{ has occurred by }n),
\qquad
v(p)=\sup_n v_n(p).
\]
For the usual nonnegative reference-superharmonic potentials that dominate the event indicator:

1. Induction gives \(v_n\le U\) for every admissible \(U\), hence \(v\le U\).
2. Passing to the limit in the finite next-step sums gives the reference reachability equation for \(v\).
3. Thus \(v\) itself is admissible and is the least such potential.

That establishes the claim under the usual definition. Whether it is exactly the library’s definition cannot be checked through `[ref]`.

Both noncomputability constructions are sound. The single-model construction deserves one extra sentence proving that its value determines the halting bits. Write
\[
r=\sum_{e\ge1}3\,4^{-e}h_e,\qquad h_e\in\{0,1\}.
\]
After subtracting the known earlier digits, the remainder is at most \(4^{-e}\) if \(h_e=0\), and at least \(3\,4^{-e}\) if \(h_e=1\). An approximation accurate to less than \(\tfrac12 4^{-e}\) distinguishes the cases using threshold \(2\,4^{-e}\). A computable \(r\) would therefore decide halting.

This argument avoids any concern about ambiguous base expansions. The finite-alphabet implementation is also legitimate: an unbounded finite record can encode the selection length and elapsed simulation time, and the kernel only performs bounded simulation on each call.

For finite-state reachability, the stated rationality claim is correct. Remove states that cannot reach the target, set their values to \(0\), set target values to \(1\), and solve the remaining transient rational linear system. Merely having finite-state kernels is insufficient if the policy or event still depends on unbounded history, as the repaired text correctly says.

The countable-mixture observation is mathematically right for a common protocol and a normalised prior. The mixture-to-\(\mu\) likelihood ratio is a nonnegative supermartingale; probability mass assigned by the mixture to transitions impossible under \(\mu\) explains why it need not be a martingale. Turning its maximal bound into the particular candidate-exclusion bound still requires checking the actual threshold definition and any prior-weight conventions. I cannot confirm those through the redactions.

The remaining matters of wording or presentation, separate from the repairs above, are:

- State the day translation as
  \[
  \epsilon_{\rm library}(n)=\epsilon_{\rm here}(n+1)=2^{-(n+1)}.
  \]
  The opening allowance sentence currently mixes the two indices.
- Fix canonical encodings and an ordering of sentences for the rational search. This removes minor representation ambiguity without changing the construction.
- Define \(\nu\) on the union of the designated atoms. Its uniqueness is on that domain, not on all propositional atoms.
- Say that intermediate emitter expressions are built on work tapes.
- Either absorb logarithmic terms into \(p(n)\), or describe the output bound simply as polynomial rather than giving the abbreviated order \(nq(n)^2p(n)\).
- In the executable-gate paragraph, state that accumulated spending starts rational and is updated by rational charges.
- The claims about exact library node counts, witness implementations, field identities and cited lemma wording remain unchecked. They should be presented as correspondence claims requiring inspection, distinct from the mathematical arguments supplied here.