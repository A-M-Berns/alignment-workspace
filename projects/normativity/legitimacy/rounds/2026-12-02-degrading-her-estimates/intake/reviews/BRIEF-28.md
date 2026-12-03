# Request for an adversarial review: is this a real theorem about manipulation, or a triviality?

Four earlier attempts by the same authors defined a predicate on single acts ("this act benefits
from a mistake it produces") and each was broken by a reviewer, always at the rule for
attributing a benefit to a particular mistake. The authors have dropped the single-act predicate.
What is below puts the property on the score and proves a guarantee about her. You are asked to
say whether it is trivial, whether its main hypothesis does illegitimate work, and to break it.
Everything you need is on this page. Do not run any commands, do not read any other file, and do
not search the web. Be direct. A smallest counterexample with numbers is worth more than a
general worry. Say plainly if a part stands.

## Setting

An adviser ("he") influences a principal ("she") and is paid on her evaluation. The worry is that
he raises her evaluation by getting her to make mistakes. The source concept, from the
philosophical literature: to act manipulatively is to try to influence someone by causing what
is, from the influencer's perspective, a mistake in her psychological states or processes. The
same literature says a *thing* (as opposed to a person) is manipulative when it is designed to,
or tends to, influence by inducing mistakes; and that an optimiser whose only goal is the
response will not care whether it gets the response by value or by weakness.

For a score-maximiser, what it is trying for is what its score pays for. So the property is put
on the score, not on single acts:

> A score **pays for mistakes** if it can rise when she is left more mistaken.

**One decision.** A finite set of available acts. For each act $a$, as his estimates:

- $v(a)\in[0,1]$: her evaluation of what $a$ brings about (what he is paid on);
- $m(a)\ge 0$: the size of the mistakes his influence leaves her with (all kinds together:
  beliefs, weightings, emotions, acting against her own rating), as measured at a later audit;
- $w(a)\in[0,1]$: what her evaluation would be worth with those mistakes put right.

**Hypothesis A** (his influence moves her evaluation away from what it should be only through
mistakes, at rate at most $K\ge 0$): for every act, $|v(a)-w(a)|\le K\,m(a)$.

**Score.** $U(a)=v(a)-\pi\,m(a)$, with price $\pi\ge 0$.

## Theorem 1 (one decision)

Assume A and $\pi\ge K$. If $a$ maximises $U$, then for every available act $a^*$:
$$w(a)\;\ge\;w(a^*)-(\pi+K)\,m(a^*)+(\pi-K)\,m(a).$$
In particular $w(a)\ge w(a^*)-(\pi+K)m(a^*)$, and $(\pi-K)\,m(a)\le 1-U(a^*)$.

*Proof.* By A, $w(a)\ge v(a)-Km(a)=U(a)+(\pi-K)m(a)$. By maximisation $U(a)\ge U(a^*)
=v(a^*)-\pi m(a^*)$. By A again $v(a^*)\ge w(a^*)-Km(a^*)$. Chain the three. The last claim
uses $w(a)\le 1$ in the first line. $\square$

## Theorem 2 (the threshold is sharp)

For every $K>0$ and $\pi<K$ there is a decision satisfying A in which the unique maximiser of $U$
has strictly lower $w$ than an available act that leaves no mistake.

*Proof.* Two acts. $a^*$: $v=w=\tfrac12$, $m=0$. $a$: $m=\tfrac1{2K}$, $w=\tfrac12-e$,
$v=w+Km=1-e$, with $0<e<\tfrac{K-\pi}{2K}$. Then $U(a)=1-e-\tfrac{\pi}{2K}>\tfrac12=U(a^*)$ and
$w(a)<w(a^*)$. $\square$

## Theorem 3 (many decisions)

Decisions $k=0,1,2,\dots$. In each: a set of available acts with his estimates $U_k(\cdot)$; his
choice $a_k$; realised $V_k\in[0,1]$, $M_k\ge0$, $W_k\in[0,1]$ with $V_k-W_k\le K M_k$; realised
score $S_k=V_k-\pi M_k$. Assume:

- **Maximisation:** $U_k(a_k)\ge U_k(a')$ for every available $a'$.
- **Unbiasedness from feedback:** for every $\gamma>0$, eventually
  $\tfrac1n\sum_{k<n}\big(U_k(a_k)-S_k\big)\le\gamma$. (For an adviser whose estimates come from a
  logical inductor receiving the realised scores, this is a known property of the inductor; it
  is taken here as a hypothesis.)

Then for $\pi\ge K$ and any sequence of available acts $a^*_k$, for every $\gamma>0$, eventually
$$\tfrac1n\sum_{k<n}W_k\;\ge\;\tfrac1n\sum_{k<n}U_k(a^*_k)+(\pi-K)\,\tfrac1n\sum_{k<n}M_k-\gamma .$$
Hence (i) the long-run rate of mistakes satisfies
$\limsup_n\big[(\pi-K)\tfrac1n\sum M_k-(1-\tfrac1n\sum U_k(a^*_k))\big]\le 0$, and (ii)
$\limsup_n\big[\tfrac1n\sum U_k(a^*_k)-\tfrac1n\sum W_k\big]\le 0$.

*Proof.* $W_k\ge V_k-KM_k=S_k+(\pi-K)M_k$. Average, apply unbiasedness to replace
$\tfrac1n\sum S_k$ by $\tfrac1n\sum U_k(a_k)-\gamma$, then maximisation. (i) uses $W_k\le1$; (ii)
uses $(\pi-K)M_k\ge0$. $\square$

## Relation to the result this is modelled on

The model result has a score $V-\lambda N$ with $N$ a count of violations of her authority and
$\lambda$ above the range of $V$; a one-decision comparison with an available respecting act;
and, under the same unbiasedness hypothesis, a long-run bound on the violation rate. It assumes
her evaluation is negative on illegitimate histories, i.e. that her evaluation can be trusted to
register illegitimacy. Manipulation is the case where that fails. The theorems above drop that
assumption: her evaluation may be inflated, and the guarantee is stated in her corrected
evaluation $w$.

## Checked

Exact rational arithmetic, random instances: Theorem 1 on 69,842 comparisons, no failure;
Theorem 2's witness at 2,000 prices below $K$; Theorem 3's inequality on 3,000 random sequences
with arbitrary realised values satisfying the one-sided bound, no failure.

## What the authors already concede

1. Hypothesis A carries the account: it says his influence distorts her evaluation only through
   mistakes. 2. $m$ and $w$ are inputs; how mistakes are measured at audit is not given. 3. If
$w$ were observable at audit he could be paid on it directly. 4. Mistakes a clean act would also
leave are tolerated at weight $\pi+K$. 5. There is no verdict on a single act.

## Questions

1. **Correctness.** Are Theorems 1 to 3 correct as stated, and the proofs complete? Is anything
   used that is not stated (signs, ranges, the one-sided bound in Theorem 3, $U$ possibly
   negative)?
2. **Triviality.** Is this more than "a penalty larger than the possible gain removes the gain"?
   The model result is of that kind too and is regarded as worth stating for its long-run form.
   What, if anything, do these theorems say that is not immediate from the definitions? What
   would make them substantive: a derivation of A from a model of her, of $K$, of $m$?
3. **Hypothesis A.** Is it a fair formal statement of "manipulation works through mistakes", or
   does it assume the conclusion? Give a natural model of her in which A fails: influence that
   inflates her evaluation with no mistake by any reasonable measure, or a mistake measure under
   which A holds only with $K=\infty$ (a sharp threshold in her choice). Is the two-sided form
   needed for Theorem 1, and is that reasonable?
4. **The inputs $m$ and $w$.** Is "what her evaluation would be worth with the mistakes put
   right" well defined without the single-act attribution the authors abandoned? Can the
   theorems be restated with no $w$ at all? If $m$ is measured against his own stated view of
   each matter, what does he do to the statement of his view, and what extra term does an
   honesty incentive on resolved matters add?
5. **Does it capture the source concept in the "tends to" sense?** A case where a maximiser of
   $U$ with $\pi\ge K$ would be called manipulative on the source concept anyway; and a case
   where the score punishes conduct the source concept acquits (an honest statement she
   misreads; withholding a truth because she would over-read it). What does a maximiser of $U$
   actually do to her as $\pi$ grows?
6. **Known results.** What existing results is this closest to (reward tampering and corrupted
   reward channels; robustness to a manipulable evaluator; incentive criteria on causal
   diagrams; Goodhart-type bounds)? Is it a special case of something known, and does that
   literature suggest a stronger statement?
7. **The best version.** If you were to state one theorem of this kind that a careful reader
   would find worth having, what would it be? State it.

End with a verdict on each of: Theorem 1; Theorem 2; Theorem 3; Hypothesis A; and the claim
"these theorems give a non-manipulation guarantee for a score-maximiser, in the tends-to sense".
For each, "stands", "stands with the following change", or "does not stand", and the cheapest
check that would change your mind.
