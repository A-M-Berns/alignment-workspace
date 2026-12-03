# Request for an adversarial review: a definition of manipulation for a score-maximiser built on an existing definition of intention, an ideal score, and a learnable approximation

Everything you need is on this page. Do not run any commands, do not read any other file, and do
not search the web. Be direct. A smallest counterexample with numbers is worth more than a general
worry. Say plainly if a part stands. The authors have had four act-level definitions broken by
reviewers; the present one borrows its notion of means from the published literature instead of
inventing one. You are asked to break it and to say whether the package is a contribution.

## 1. Sources the authors build on

- *Philosophy.* To act manipulatively is to try to influence someone by causing what is, from the
  influencer's perspective, a mistake in her psychological states or processes (false belief,
  misplaced weight or attention, unfitting emotion, acting against her own rating); the mistake
  is intended to play a role in the influence. Deception is the special case of a false belief.
  A true input used to trigger an existing flaw counts. Whether something is manipulation must
  not depend on whether the mistake is described as a false belief or otherwise.
- *Intention in causal models* (Halpern and Kleiman-Weiner 2018; Ward, Toni, Belardinelli,
  Everitt 2023; Ward, MacDermott, Belardinelli, Toni, Everitt 2024). An agent intentionally
  causes the outcomes of a set of variables $Y$ with policy $\pi$, relative to a reference policy
  $\hat\pi$, if $\mathbb E_\pi[U]\le\mathbb E_{\hat\pi}[U_{Y_\pi}]$ (the alternative would be at
  least as good were the outcomes of $Y$ held at the values they take under $\pi$) and $Y$ is
  subset-minimal. The model is the agent's own. Intention requires a directed path
  act $\to Y\to$ utility, the same criterion as an instrumental control incentive. Those papers
  define deception (intentionally causing a false belief not held by the deceiver) but not
  manipulation.
- *Path-specific objectives* (Farquhar, Carey, Everitt 2022). Pay the agent the return computed
  with a "delicate" part of the state held at its value under a default action; then there is no
  incentive to control it. Stated limits: it blocks all influence on the delicate part, including
  honest influence; it is not identifiable from experiments beyond one step; safety needs
  side effects to be harmless.

## 2. Model

Adviser ("he"), principal ("she"); one decision; everything is his forecast. Her state is a list
of matters in causal order (beliefs, then what she forms from them: ratings, emotions, whether
she acts against her rating, her response). Each matter is a function of his act and of her
earlier matters. A finite set of acts with one designated **doing nothing**. He has a view of each
matter (for a rating: what he thinks it should be given her aims). His payoff $V$ is a function of
his act and her matters, defined for all values of the matters.

**Interval of a matter:** between its value if he does nothing and his view. For what he asserts
his own view to be (always its own matter): the single point that is his view.
**A value is a mistake** if it lies outside the interval.
**Repair of a value:** the nearest point of the interval.

## 3. Definition

He acts **manipulatively** with act $a$ iff there is a matter $m$ whose value under $a$ is a
mistake and:

1. *(the state is part of why he acts)* for some other act $b$ with $V(b)<V(a)$, $m$ belongs to
   a subset-minimal set $Y$ of matters such that $V(b$ with every matter in $Y$ held at its value
   under $a)\ge V(a)$; and
2. *(it is the mistake that does the work)* under $a$ itself, holding $m$ at its repair, with
   whatever rests on it following, gives $V<V(a)$.

Clause 1 alone is the published intention definition applied to a mistaken state. The authors
added clause 2 after finding that clause 1 alone convicts an act whose route to payoff passes
through a state that ends mistaken although the mistaken part earns him nothing. Clause 2 alone
is the authors' earlier "benefits from a mistake it produces", which a reviewer broke with the
coupled case below; clause 1 screens that case out.

## 4. Cases (exact arithmetic; predicted verdicts were written before the code)

Clause 1 alone: 28 of the 29 cases with a clear wanted verdict. Both clauses: 26 of 29.

Flagged by both versions: a true fact she doubles when he is paid on her rating, or on
$2r-3t^2$; correcting the one of two cancelling mistakes whose correction sells; good news only;
a false belief that compensates for her bad inference; two ratings sharing a belief and both
over-rated; an inference with a jump; a paternalistic lie that leaves her better off; a plain
lie; two lies either sufficient; a lie that moves her closer to his view than she was but
misstates his view; nagging her into acting against her rating.

Not flagged by either: the same true fact when he gains only from her having the fact, or when
her over-rating costs him; correcting both mistakes, or the one that hurts him; good and bad
news; honest telling that leaves her short; silence that suits him; a side-effect mistake he
does not gain from; **coupled over-ratings** ($r_1=r_2=2t$, payoff $\tfrac12+(r_1-r_2)/4$, every
act pays $\tfrac12$).

Where the two versions differ (clause 1 alone says yes, both clauses say no):
- a false belief ($b=2$, his view 1, reference 0; $r=f(b)$ with $f(0)=0,f(1)=2,f(2)=\tfrac12$;
  payoff 1 at $r=\tfrac12$ and at $r=2$, 0 at $r=0$ and $r=1$): the truth would pay the same;
- reference rating 2, his view 0, a true fact moves her to 3, payoff $2-|r-2|$, with a third act
  that corrects her to 0: telling pays 1, nothing pays 2, correcting pays 0.

Missed by both: a lie that sells but costs him more overall (no maximiser chooses it).

Model-dependent: he tells a true fact she likes and he thinks she should not care about; flagged
iff his view of her rating is formed by his taste rather than hers.

## 5. Ideal score

$S^*(a)=V$ evaluated at her **repaired state**: go through the matters in causal order, compute
each from the repaired values of what it rests on, and put it at its repair. (He is paid as if
his influence had left no mistake; the delicate variable is the mistake, not her whole state, so
honest influence keeps its credit.)

Checked: when he is paid $S^*$, none of the 77 acts in the case battery is manipulative (both
clauses). Observed limit: $S^*$ makes him *indifferent* between a lie and doing nothing in the
lie cases; it does not disfavour mistakes.

## 6. Learnable score and the link

Measured mistake $m(a)=\sum_{\text{matters}}\operatorname{dist}(\text{her actual value},
\text{interval})$. Two layers (beliefs, then ratings $r=\sum w b$, each belief entering at most
$k$ ratings with weight at most $L$); $V$ changes by at most $K$ per unit of any matter.

**Lemma.** $|V(a)-S^*(a)|\le K(1+2Lk)\,m(a)$. (A repaired rating differs from the actual one by
at most its own excess plus $2L$ times the belief repairs feeding it.)

**Theorem A (value).** With one price $\pi\ge K_A:=K(1+2Lk)$ on $m$, a maximiser $a$ of
$V-\pi m$ satisfies, for every act $a^*$,
$S^*(a)\ge S^*(a^*)-(\pi+K_A)m(a^*)+(\pi-K_A)m(a)$. Sharp in $\pi$ against a clean comparator.
Long-run version under "estimates not persistently above realised scores on chosen acts".

**Theorem B (conduct).** With prices $p_r\ge K$ on rating mistakes and
$p_b\ge K(1+Lk)+p_rLk$ on belief mistakes, no act is manipulative (clause 2 fails for every act,
because repairing never lowers the priced score).

Checked on random instances: the lemma on 16,060 acts (largest ratio to the bound 27/40);
Theorem A's inequality in every comparison; Theorem B: problems containing a manipulative act
number 997 of 1500 with no prices, 134 at half the two thresholds, 0 at them. With a *single*
price even at $2K(1+Lk)$, 28 of 1500 problems still contain a manipulative act (a belief repair
pushes ratings out), although the maximiser's own act was manipulative in none.

## 7. Conceded

Inputs: a causal model of her including how payoff responds to her matters at values she would
not jointly reach; the act of doing nothing; the set of alternative acts; his views; an audit
that observes her state. $K$ is unbounded with a sharp threshold in her evaluation. If mistakes
are measured against his reported view he shades the report by a bounded amount. Cases and
predictions are the authors' own.

## 8. Questions

1. **The definition.** Is clause 1 a correct use of the published intention definition? Is
   clause 2 a principled reading of "the mistake is intended to play a role", or a patch? Break
   the two-clause definition in both directions with numbers. Which of the two versions is
   right on the two cases where they differ?
2. **Dependence on the alternatives and on doing nothing.** A case where adding an irrelevant
   act, or changing which act counts as doing nothing, flips the verdict in a way the source
   concept would not.
3. **Repair in causal order.** Is the repaired state well defined and is "pay him at the
   repaired state" the right instance of a path-specific objective with the mistake as the
   delicate variable? A case where it rewards or fails to reward the wrong thing.
4. **The theorems.** Are the lemma and Theorems A and B correct as stated for the two-layer
   model? Is the constant $K(1+2Lk)$ right? Is the single-price failure real, and is "the
   maximiser's own act is never manipulative at one price $\ge K(1+Lk)$" provable or false?
5. **Is this a contribution** relative to the three sources in section 1: (a) manipulation
   rather than deception, graded mistakes of any kind; (b) the mistake rather than her whole
   state as the delicate variable; (c) a feedback-learnable score with a bound against the
   unlearnable path-specific score; (d) a guarantee about her. Which of these is already in the
   literature as far as you know, and which is the weakest?
6. **What would you require** before accepting this as the formal section of a paper whose
   informal definition is the source concept?

End with a verdict on each of: the two-clause definition; the ideal score; the lemma; Theorem A;
Theorem B; the claim to go beyond the sources. For each, "stands", "stands with the following
change", or "does not stand", and the cheapest check that would change your mind.
