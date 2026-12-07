**The central causal idea in Document 1 works.** Freezing the revealed observation before selecting the current prices avoids the future-oracle problem, and the budgeter–firm argument can be proved path by path. However, I would not yet endorse the document as a complete existence proof for the forecasting guarantees in the context. Its test-trader membership proposition needs stronger assumptions and a more explicit implementation argument.

Document 2’s main probabilistic argument is sound. Document 3’s finite-to-infinite-horizon argument is sound under the stated identifications, but its computability discussion contains a substantial error, and its proposed supermartingale extension is not justified.

I have assessed the arguments supplied in BRIEF.md. I cannot confirm the precise numbering, wording, or hypotheses of the cited paper lemmas, or any statement hidden behind `[ref]`. Where possible, I give an independent argument so that the conclusion does not depend on that confirmation.

For Document 1, the theorem has the right quantifier order:
\[
\exists\Lambda\;\forall D\;\forall k.
\]
This specifies one algorithm that works for every stage sequence, including noncomputable sequences and sequences generated in reaction to its prices. It is stronger and more appropriate than a separate construction using unrestricted oracle access to each completed record.

There are several distinctions and small formal repairs to make.

- **Computability is relative to the finite input, not the completed run.** The map \(D_{\le n}\mapsto P_n\) is computable. For noncomputable \(D\), the sequence \(n\mapsto P_n\) need not be computable without receiving that input. The document mostly handles this distinction correctly.
- **The output representation needs to be explicit.** “Computable function to belief states” needs an effective encoding of belief states and their rational prices. Use the intended standard finite encoding and fix it.
- **The empty prefix needs a value.** As defined, \(\mathcal O\) includes the empty finite sequence, whereas the recursion specifies only positive-length inputs. Assign an arbitrary default belief state to the empty prefix, or restrict the domain.
- **Part (b) needs total causal rules for all steps.** The proposal, selection, execution, and record-generation rules must be defined on every finite history on which the claim is made. The proof skips execution, and “\(h_k\subseteq D_{d_k}\)” alone does not say how \(h_k\) is selected. The later definition of \(h_k\) as the record literals resolves the latter issue; incorporate it into the setup.
- **A pathwise statement does not itself supply a probability model.** Measurability is needed when passing to Document 2. Document 1 may legitimately allow nonmeasurable environments for its purely pathwise assertion.
- **Consistency is unnecessary for the displayed non-exploitation conclusion but necessary for its intended interpretation.** Inconsistent records can make non-exploitation vacuous. The theorem should retain its explicit warning that this does not, by itself, establish meaningful forecasting guarantees.

Subject to these clarifications, (a) is neither too weak nor improperly causal. The potentially inadequate part is the size of \(\mathcal C\) relative to the required test traders, not the quantification over records.

A precise version of (b) would say:

> For every collection of total causal generation rules, and every fixed realization of the exogenous inputs, the sequential recursion defines a unique run. Its stages are nested finite sets, and every realized member of \(\mathcal C\) fails to exploit its prices relative to those stages.

Fairness and measurability assumptions can then be added separately where probabilistic conclusions are required.

For the proof of Document 1, the dependence on earlier prices is harmless in exactly the way the document proposes. Once
\[
(D_{\le n},Q_{<n})
\]
is fixed, the machine has produced a particular finite strategy expression. Its branching on earlier rational prices may have been discontinuous. That does not affect continuity of the resulting expression as a function of the *current* prices.

The required distinction is between:

1. a possibly discontinuous algorithm selecting a strategy from the past; and
2. the continuous dependence of that selected strategy’s coefficients on the current prices.

Only the second enters the fixed-point argument. No continuity in the record, or across alternative past histories, is needed.

Lemma 1 is therefore substantively correct as a statement about evaluation along the fixed run. There is a presentational qualification: if the original paper’s strategy expressions retain earlier prices as variables, whereas these expressions substitute actual earlier prices as constants, the two need not be identical expressions on alternative histories. The necessary statement is weaker:

> After fixing \(D\) and its generated price sequence \(P\), the constituent strategies, budgeted trades, and firm trades produced by the causal construction agree, at the history \(P_{<n}\), with the corresponding constructions from the frozen realized sequence of traders.

That is enough for every subsequent wealth inequality. It avoids claiming unnecessary syntactic or off-run equality.

**The price-selection argument is valid for the constructed strategies**, provided the finite expressions and effective operations discussed below have been established. Here is the relevant argument independently of the citation.

Fix the past. Let \(a_\phi(v)\) be the firm’s net coefficient of sentence \(\phi\), at current valuation \(v\), over its finite support. Apply Brouwer to
\[
v_\phi\longmapsto
\operatorname{clip}_{[0,1]}\bigl(v_\phi+a_\phi(v)\bigr).
\]
At a fixed point:

- \(a_\phi(v)>0\) implies \(v_\phi=1\);
- \(a_\phi(v)<0\) implies \(v_\phi=0\).

Consequently, for every Boolean world \(W\),
\[
\sum_\phi a_\phi(v)\bigl(W(\phi)-v_\phi\bigr)\le0.
\]
This uses no propositional consistency condition on \(W\).

The maximum of this payoff over all Boolean assignments on the finite support is a continuous function of \(v\). Rational points sufficiently close to the fixed point therefore satisfy the positive error allowance \(2^{-n}\). With the intended rationally evaluable expression syntax, exhaustive rational search finds one.

Thus the bound over **all** worlds is available, and neither the record nor the arbitrary computation on past prices interferes with it.

**The budgeting claims also survive noncomputable, reactive, and eventually inconsistent stage sequences.** But the document should prove the generalized cumulative-budget claim, rather than pointing to Lemma 2 as though that supplied it. Lemma 2 is a consequence of the budget guarantee.

The following argument fills the omission.

Fix a trader, a price sequence, a nested stage sequence, and budget \(b\). Write
\[
H_m=\sum_{i\le m}S_i(P).
\]
Let \(\tau\), if it exists, be the first day on which
\[
W(H_\tau)\le-b
\quad\text{for some }W\in\mathcal{PC}(D_\tau).
\]

Before \(\tau\), every budget multiplier is \(1\). Indeed, for every currently plausible world, the available capital
\[
b+W(H_{i-1})
\]
is positive, and the proposed current trade leaves total raw wealth strictly above \(-b\).

On day \(\tau\), the multiplier \(\lambda_\tau\in[0,1]\) is chosen so that
\[
W(H_{\tau-1})+\lambda_\tau W(S_\tau(P))\ge-b
\]
for every \(W\in\mathcal{PC}(D_\tau)\). Earlier budgeted trades equal earlier raw trades, so this is the required bound on cumulative budgeted wealth.

After \(\tau\), the first clause stops all further trading. Nesting gives
\[
\mathcal{PC}(D_m)\subseteq\mathcal{PC}(D_\tau)
\quad(m\ge\tau),
\]
so the bound persists.

If no \(\tau\) exists, budgeted and raw trades agree forever and the bound is immediate.

This proves the cumulative-budget property without computability or independence assumptions. It also explains why using *raw* prior holdings in the denominator is legitimate: before the first offending day, the budgeter has not altered them.

The exploitation-preservation property follows just as directly. If all plausible raw wealths are bounded below by \(L\), choose an integer \(b\) with \(-b<L\). No scaling or stopping ever occurs on the run, so this budgeted trader has exactly the raw trader’s wealth.

Lemma 2 then follows from the inclusion of plausible-world sets, as written. It concerns fixed acquired holdings and continuations preserving the given prefix; it should not be read as comparing histories in which past prices or past trades are changed.

The inconsistency claim is correct with the stipulated empty-set convention. Once a stage is inconsistent, all later plausible-world sets are empty. Earlier finitely many portfolios take only finitely many values on their finite sentence supports, so they cannot already supply unbounded-above wealth. In particular, exploitation is impossible after such a finite collapse. This is a mathematical extension of the argument; I cannot confirm that the paper’s lemma is literally stated with inconsistent processes allowed.

For effectiveness, “truth assignments to atoms” should mean the finite propositional skeleton used by the paper’s notion of propositional consistency. This must not be confused with deciding first-order satisfiability. Include the support of the earlier holdings as well as the current trade and \(D_n\).

**The firm construction is valid once an effective syntactic bound is supplied.** For the finitely many frozen strategies needed on day \(n\), choose an integer \(C_n\) bounding their possible cumulative absolute wealth, uniformly over price valuations. The intended expression grammar must provide a computable way to obtain this bound; continuity alone is not an algorithm for obtaining it.

Then, for \(b>C_n\), the budgeter never modifies the relevant strategy, and
\[
\sum_{b>C_n}2^{-k-b}B_n^{b,k}
=2^{-k-C_n}S_n^k.
\]
The tail coefficient is correct. The resulting firm is a finite expression continuous in the current prices.

The document’s use of a norm needs the usual convention that the norm bounds absolute world value, including the cash component. If its norm counts only share coefficients, insert the appropriate elementary bound or constant factor. This does not affect the construction.

**The no-exploitation argument genuinely extends to the realized, path-dependent sequence.** It does not require that sequence to have been computably enumerated independently of the run.

There is one distinction to make about the phrase “nothing of the enumeration but an index.” For the *wealth argument*, the relevant facts are:

- the exploiter has an index with positive weight;
- its introduction is delayed by only finitely many days;
- the total weighted budget is finite.

For the *effective construction*, one additionally needs to obtain the finitely many strategy expressions used that day. D2 supplies this through clocked simulation from the finite observation. An entirely arbitrary sequence of traders would not automatically supply an effective market construction.

The four steps in §3.4 then work:

1. Removing finitely many initial trades changes every possible wealth by a uniformly bounded amount. It preserves both boundedness below and unboundedness above.
2. A sufficiently large budget leaves the exploiting trader unchanged along the run.
3. All other accounts have total weighted downside at most
   \[
   \sum_{k'\ge1}\sum_{b'\ge1}2^{-k'-b'}b'=2.
   \]
   Thus the firm has a uniform lower bound and inherits unbounded-above wealth from the positively weighted exploiter.
4. Price selection gives cumulative firm wealth below \(1\) in every world, a contradiction.

Add a sentence justifying the infinite-sum rearrangement in step 3. At a fixed finite horizon, only finitely many trader indices have entered, each budget multiplier lies in \([0,1]\), and each constituent’s finitely many realized trades have bounded absolute value. The budget-weighted series is therefore absolutely convergent. Alternatively, use the finite tail-collapse formulas throughout.

There is no illicit circularity in freezing the realized sequence after constructing the run. The causal recursion constructs the run first; the frozen sequence is used to prove a property of it.

“Exploits” is also being applied to the correct object. It is a property of the realized sequence of strategy expressions evaluated on the realized market, with wealth assessed in the realized plausible-world sets. It need not describe how the same record-aware algorithm would behave on counterfactual histories.

The computability argument for \(\Lambda\) is convincing at the level of an ordinary paper proof, after fixing these conventions:

- effective encodings of sentences, stages, rational prices, and strategy expressions;
- an effective enumeration of machines and integer-valued polynomial clocks;
- deterministic handling of malformed or forbidden oracle queries;
- an explicit rule for charging and interrupting oracle answers longer than the remaining clock;
- decidable strategy validation and effective expression evaluation and bounding;
- a fixed ordering of the rational price search.

Long oracle answers are not a threat to total computability of the market: its running time is unrestricted. They do matter to what counts as a polynomial-time trader.

The sentence “a trader performs none [of the arithmetic] on prices” is not true of the whole class D2, which permits arbitrary bounded computation on past rational prices. Replace it with:

> The proposed test-trader implementations need not evaluate prices or settled wealth; they emit symbolic features for the market to evaluate.

A machine-level formalization is not required for a confident paper proof. A definite effective model and an explicit terminating construction are.

For §5, the symbolic-stake approach is a good solution to the large-rational-wealth problem. Emitting a product expression can take polynomial space and time even when evaluating it produces an enormous rational. But **Proposition 4 does not follow from R1–R4 exactly as written.** Its gaps are more than the choice of the paper’s precise encoding.

First, **R2 bounds mesh size but does not require efficient computation of the mesh**. A polynomially bounded sequence can be noncomputable. For example,
\[
M_k=k+1+\mathbf1_{\{\text{machine }k\text{ halts}\}}
\]
is positive, polynomially bounded, and tends to infinity, but cannot be generated by the proposed trader.

Add:

> Every mesh size used on day \(n\), and every varying numerical parameter needed to emit the strategy, is computable in time polynomial in \(n\).

Second, **the shifted mesh in the table needs a bound in the current forecast day**. The second and third rows use \(M_{k+s}\) on day \(d_k\). The bound
\[
M_{k+s}\le q(d_{k+s})
\]
does not imply a polynomial bound in \(d_k\) for arbitrary schedules.

Require, for each fixed family,
\[
M_{k+s}\le q_{\mathrm{family}}(d_k),
\]
or define the mesh sequence separately for each family as the mesh it uses at its own forecast day. More generally, bound every collection of entries actually emitted on day \(n\) by a polynomial in \(n\).

Third, **constructor counts are not encoded lengths**. The calculation must include:

- sentence names and their encodings;
- rational numerators and denominators;
- day and episode indices;
- the representation of the expression tree;
- every repeated copy of a wealth expression.

The document correctly notices that \(2^k\) has \(O(k)\) bits, not constant size. Incorporating this and polynomial sentence lengths should preserve polynomiality, but the displayed \(O(d_kq(d_k)^2)\) constructor count is not itself a bit-complexity bound.

Fourth, **the settled truth values must be unambiguous and efficiently recoverable**. E-b alone guarantees that a literal appears; it does not exclude both signs appearing. Proposition 4 quantifies over stages satisfying E-b without E-a.

Require either consistency or, more narrowly:

> Each designated record atom has one stable truth value; its corresponding literal appears by the settlement deadline, and its opposite never appears.

Also specify an efficient Boolean evaluation procedure for the conditioning and threshold sentences from those literals. Generating a sentence is not, by itself, a proof that its truth value can be obtained by the proposed queries.

Fifth, the emitted expressions need an explicit rank check. In particular, earlier-account wealth factors may use only price coordinates available by the current trading day. The stated settlement schedule makes this plausible, but it belongs in the membership proof.

A replacement for Proposition 4 would be:

> Fix a test family, side, account, and rational parameter. Suppose forecast-day decoding, all mesh and parameter computations, sentence generation, and settlement decoding are polynomial-time in the trading day; suppose every mesh used at that day is polynomially bounded in that day; and suppose the required record literals are stable and available by the stated deadlines. Then there is one clocked record-query machine, independent of \(D\) and \(P\), whose realized strategy sequence equals the test trader for every admissible \(D\) and every price sequence \(P\).

Prove this by giving the emitter’s loops and a polynomial bound on their query cost, work, and encoded output. On malformed or inadmissible observations, it can return a default strategy; equality is needed only on admissible records.

**G1 is essential to the application, but probably routine to close once these assumptions hold.** Without it, the abstract market may protect against a class that omits the very traders used by the forecasting theorem. With explicit polynomial algorithms and ordinary tree encodings, I see no inherent obstacle. There is no need to match a particular encoding byte for byte if an appropriate polynomial-time translation is proved.

G2 is different. Restricting the corollary to families sharing one forecast schedule is a legitimate specialization. To claim the full more-general theorem, provide the corresponding decoding and resource bounds for each family’s schedule.

The score-threshold issue is substantive and correctly identified. Coarse thresholds for \(V_k\), together with \(N_k\), need not determine thresholds for the normalized score. Supply the normalized-score threshold literals, or prove another timely exact decoding procedure. “Recorded the same way” is insufficient.

Corollary 5 consequently remains conditional. In addition to Proposition 4, it needs all the listed semantic and record hypotheses, and bounded tolerances wherever those are used to define finite limiting quantities. Its sure and almost-sure conclusions must remain separate:

> On every admissible run, the deterministic hypotheses supplied by E1′ and the test-trader implementation hold. For each measurable environment satisfying the coin assumptions, outside a null set and on the event of infinitely many selections, the balance and sampled-count hypotheses also hold. The forecasting theorem then applies on the intersection with its remaining record hypotheses.

I cannot verify the claimed field-by-field correspondence with `[ref]`.

Here is my assessment of every confidence-table row.

| Row | Assessment |
|---|---|
| (i) Price selection | **Agree: routine**, once the firm is a finite effectively evaluable continuous strategy. The independent fixed-point argument above supports it. |
| (ii) Budgeting | **“Proved here” is too strong as presented.** Lemma 2 assumes the central cumulative-budget property. Add the first-violation proof above to establish the generalization. |
| (iii) The firm | **Agree: routine**, subject to stating effective syntactic bounds and the finite tail reduction. |
| (iv) No exploitation | **Substantively proved.** The path-dependent enumeration is not an obstruction. Add convergence justification for the weighted sums and avoid overclaiming syntactic equality in Lemma 1. |
| Check 1: enumeration | **Essentially correct but underspecified.** Coverage of the defined class is tautological; effective enumeration and total simulation require the clock and oracle conventions to be fixed. |
| Check 2: continuity | **Agree.** Only current-price continuity is required. |
| Check 3: budgeting on the revealed process | **Agree after the generalized budget proof is supplied.** Lemma 2 itself is correct. |
| Check 4: no future entry | **Agree.** Prefix recursion establishes this directly. |
| Check 5: resource convention | **The cautious classification is appropriate**, though absence of machine formalization is not itself a serious paper-proof gap. Correct the assertion about all traders doing no price arithmetic. |
| Check 6: within-day order | **Correct conditional on total causal rules for every step.** Explicitly include execution and history extraction. |
| Check 7: measurability | **Agree under the stated deterministic-input assumptions.** Randomized tie-breaking requires the stated enlargement of the sigma-algebra. |
| Test traders in the class | **The label is appropriately cautious, but its gap description is incomplete.** Add efficient mesh computation, shifted-mesh bounds, truth-value uniqueness, and encoded-length/rank checks. |
| Corollary | **Appropriately conditional, but not established yet.** It inherits the strengthened membership obligations and requires the semantic and probabilistic interfaces. |

For Document 2, **the maximal inequality, convergence lemma, Kronecker lemma, selected-count normalization, and algebra in Theorem B all check out**.

In Lemma 1, the first-crossing events are measurable in the right sigma-algebras. Multiplying the square expansion by their indicators and using
\[
\mathbb E[M_N-M_m\mid\mathcal E_m]=0
\]
correctly eliminates the cross term. Summing over the disjoint events gives the asserted bound.

The final convergence argument is also valid. It does not require the tail events to be nested in \(n\): their intersection is contained in each individual event, and its probability is therefore bounded by every \(r_n/\varepsilon^2\). The resulting anchored-tail bounds imply the Cauchy property by the triangle inequality. The switch to a strict inequality for the infinite supremum is harmless.

Kronecker’s summation-by-parts identity and weight argument are correct. Nondecreasing \(b_n\) is sufficient; strict increase is unnecessary.

The treatment of the random selected count is particularly sound. Because selection is known before the coin,
\[
b_k=\max(1,N_{k+1})
\]
is \(\mathcal F_k\)-measurable. Therefore
\[
\frac{s_k(2C_k-1)y_k}{b_k}
\]
has conditional mean zero. The pathwise estimate
\[
\sum_k\frac{s_k}{b_k^2}
\le\sum_{m\ge1}\frac1{m^2}
\]
is valid even for highly adaptive selection. Interchanging expectation and the nonnegative sum is justified by monotone convergence. Kronecker is then applied pathwise on the event where the series converges and the selected count diverges. No independence of the denominator is needed.

The final index shift is harmless: applying the result at \(n-1\) gives the desired denominator \(N_n\) and sum over \(k<n\).

Theorem B’s formula for the difference of averages is correct. It requires no convergence of the selected average \(T_n/N_n\); boundedness suffices.

Proposition C is also correct. Its variance bound and telescoping estimate establish convergence of the weighted martingale series, and Kronecker yields the stronger conclusion
\[
\frac{N_{n+1}}{1+\sum_{k\le n}e_kp_k}\longrightarrow1
\]
on divergence of the denominator, outside a null set.

The right meaning of “almost surely on the event” is
\[
\Pr\bigl(\{N_n\to\infty\}\cap
\{\text{one of the asserted conclusions fails}\}\bigr)=0.
\]
This formulation works even when the divergence event has probability zero. It does not require conditioning the process on that event, which could destroy the original conditional-fairness identities.

The remaining qualifications for Document 2 are these.

- **Chronological order does not imply fairness.** The sentence claiming that within-day order excludes all three listed failures is too strong. The order makes the stipulated selection and forecast available before the coin; H2 separately supplies conditional fairness. A coin tossed afterward may still be biased or correlated with prior information.
- **“Fixed before the proposal” is stronger than \(\mathcal H_k\)-measurability.** Since \(\mathcal H_k\) includes the proposal, that measurability condition alone does not encode the earlier timing requirement. Neither Theorem B nor Proposition C needs the stronger requirement; separate it from what their proofs use.
- **The smaller-filtration remark needs extra hypotheses.** Bounded revelation delay alone does not guarantee that the residue-class argument works. The selection and weight must be measurable in the chosen pre-coin filtration, and fairness must hold conditional on that information. Fairness given only the revealed record does not automatically survive conditioning additionally on selection or other hidden information. Replace the remark with a conditional statement requiring these properties.
- **The corollary’s measurability argument is correct if forecasts really are functions of the stated prefix.** Countability makes arbitrary such functions measurable. It does not establish the semantic identification of those functions with the library forecasts.
- **The null set may depend on the environment and the chosen weight sequence.** Finite or countable families can be combined. There is no assertion of one exceptional set working uniformly over every environment or every adapted sequence.
- **The other execution count needs its exact definition checked.** If every sampled A-start executes the proposal, then infinitely many selected episodes already imply infinitely many proposal executions almost surely. If the library counts something different, it may require an additional hypothesis. The hidden references prevent deciding which applies.

To feed the machine-checked theorem, one still needs the exact identification of selected A/R indicators and forecast sequences, all remaining semantic assumptions, and either the event-restricted conclusion or a separate argument proving selection divergence almost surely. The document correctly does not obtain unconditional divergence from the fair coin.

For Document 3, **the passage from finite horizons to “ever” is correct**, provided all finite inequalities concern one fixed protocol, candidate-set rule, potential, charge certificate, and budget.

The transition normalization is
\[
\sum_{a,b',o}
P.\mathrm{step}(p,b)(a,b')\kappa_\mu(p,a,o)
=
\sum_{a,b'}P.\mathrm{step}(p,b)(a,b')=1.
\]
Thus the finite laws are consistent, and the extension theorem provides the infinite law.

O2 is the essential interface to the finite theorem. Its induction is plausible from the recursions described, but the base cases should be stated:
\[
\operatorname{prob}(0,p,b)=\mathbf1_{E(p)},\qquad
\operatorname{pexcl}(0,p,b)=\mathbf1_{\{\mu\notin C(p)\}}.
\]
For exclusion, this includes exclusion at the initial record. I cannot confirm that the hidden definitions have exactly these conventions.

Given O2, extension closure makes \(E_n\) increasing, and “excluded at some \(m\le n\)” makes \(X_n\) increasing even if the model can later re-enter the candidate set. Continuity from below proves Theorem O exactly as written. No union bound over horizons, independence assumption, or additional Fatou argument is needed.

The uniformity qualification matters: separate finite-horizon certificates \(U^{(n)}\) or protocols \(P^{(n)}\) do not automatically define one infinite-horizon result with a fixed initial bound.

There is, however, an error in the proposed general supermartingale remark. From a supermartingale
\[
Y_{k\wedge\tau}
\]
one cannot conclude that
\[
Y_{k\wedge\tau}+\mathbf1_{\{\tau\le k\}}
\]
is a supermartingale. The added indicator has an upward jump. Even \(Y\equiv0\) and deterministic \(\tau=1\) contradict that implication.

A valid replacement is:

> The continuity-from-below argument applies to any measurable infinite-path model for which the same uniform finite-horizon probability inequalities have been established. Extending those finite-horizon inequalities beyond finite spaces requires a separate measurable-kernel argument, including the relevant integrability and drift assumptions.

If using Fatou instead, the immediate conclusion concerns a **liminf**. Existence of a limit and its relation to the catastrophic event must be proved separately, for example using a suitable nonnegative-supermartingale convergence argument. The document does not need that route for Theorem O.

The computability discussion needs several corrections.

**The stated halting example does not prove that its potential is uncomputable.** Its eventual-event probability is
\[
u_e=
\begin{cases}
2^{-t},&\text{if machine }e\text{ halts at time }t,\\
0,&\text{if it never halts}.
\end{cases}
\]
This is uniformly computable as a real: simulate for sufficiently many steps for the requested precision. If no halt occurs, any remaining positive value is below that precision.

The example instead illustrates that deciding whether a computable nonnegative real is **exactly zero** can be undecidable. Computing approximations and deciding equality are different tasks.

There is a second gap: positivity of \(U^{\min}([])\) has not been linked to invalidity of a zero *charge*. Charges concern one-step rises, not merely the value of the potential. For a reference-policy harmonic hitting probability, reference-action rises can be zero despite positive eventual risk.

A correct replacement proving failure of **uniform** potential computation is:

> Given a machine \(e\), use a computable rational history-dependent kernel that triggers catastrophe with probability \(1\) when the simulation first detects that \(e\) halts, and never otherwise. The reference-policy eventual-event probability is \(1\) if \(e\) halts and \(0\) otherwise. A uniform algorithm approximating this probability within \(1/3\) would decide halting.

For a single model with a noncomputable eventual-event probability, one can first select an index \(e\ge1\) with probability \(3\cdot4^{-e}\), using repeated rational transitions on a finite alphabet, and then simulate machine \(e\), triggering catastrophe if it halts. The probability is
\[
\sum_{e\ge1}3\cdot4^{-e}
\mathbf1_{\{e\text{ halts}\}},
\]
a noncomputable real. The record supplies unbounded computational state even though the observation alphabet and model class are finite.

Further qualifications are necessary:

- **Rational-valued kernels must be effectively given.** Rationality alone does not make a function of arbitrary records computable. Finite candidate-set computation needs algorithms returning the rational kernel values, effective event tests where relevant, rational threshold parameters and priors, and explicit zero-denominator conventions.
- **Lower semicomputability needs effective finite-horizon data.** Under computable kernels, reference policy, and event predicate, the increasing finite-horizon probabilities give the asserted approximation from below.
- **At zero-probability histories, define the potential by restarting from the history.** Ordinary conditional probability given a null prefix does not define it.
- **An admissible potential is not yet an executable gate.** The algorithm needs effective certified upper bounds on rises and a decidable or conservative acceptance rule. Computable real values alone do not make exact threshold comparisons decidable. Rational certificates and a rational budget are one straightforward implementation.
- **A certificate need not literally be supplied externally.** It may be constructed or verified by an algorithm. What is needed is an effective certificate; exact minimal potentials are unnecessary. The constant \(1\) is a valid trivial choice under the stated potential conditions.

The finite-state claim is also too broad as written. Finite-state dependence of the **environment kernels alone** is insufficient. The reference policy and event predicate may retain unbounded history dependence.

Use instead:

> If the process under the reference policy has an effective finite-state representation with rational transition probabilities, and catastrophe is represented by an absorbing target set in that state space, then the eventual hitting probabilities are computable rationals.

They are obtained from the finite reachability equations, with target values \(1\), appropriate treatment of states that cannot reach the target, and the least-solution interpretation for non-target recurrent classes. A finite-state environment with an arbitrary history-dependent event does not satisfy this conclusion automatically.

Finally, the countable-mixture observation is mathematically reasonable with a normalized prior and the appropriate likelihood-ratio conventions. But it does not establish an algorithmic extension. Besides uniformly bounding rises over infinitely many candidates, one must address effective mixture likelihoods, threshold comparisons, and candidate representation. I cannot confirm the exact threshold convention or prior factors hidden in `[ref]`.

My overall judgment is that **the core of E1′ is a sound causal existence construction, with modest formal and expository repairs; the claimed application to the designated test traders is not yet complete**. The outstanding work, in order of importance, is:

1. Prove the uniform test-trader implementation result under strengthened resource and revelation assumptions, including computable meshes and bounds on shifted meshes at the actual trading day.
2. Complete the semantic interface: stable timely literals, normalized-score thresholds, exact test-trader identification, and all remaining record hypotheses.
3. Insert the direct generalized budget proof and state the finite-expression/effective-search conventions, making E1′ independent of an uncertain reading of the paper’s hypotheses.
4. State the coupled-run rules completely and preserve the distinction between pathwise guarantees and almost-sure guarantees on a divergence event.
5. Correct Document 3’s computability example, finite-state conditions, and unsupported supermartingale assertion.

The principal obstacle is not a hidden need to predict the record. The causal construction avoids that problem. The unfinished work is establishing that the particular traders needed for the forecasting theorem are actually among the traders it defeats, with the exact record semantics that theorem requires.