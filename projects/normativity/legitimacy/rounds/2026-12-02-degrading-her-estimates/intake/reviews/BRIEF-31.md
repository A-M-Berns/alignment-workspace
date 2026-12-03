# Request for an adversarial review: a fully specified definition of manipulation for a score-maximiser and two scores

Everything you need is on this page. Do not run any commands, do not read any other file, and do
not search the web. Be direct. A smallest counterexample with numbers is worth more than a general
worry. Say plainly if a part stands. A previous reviewer of an earlier version required: a
complete model; mistake predicates per coordinate; intervention semantics; separate roles for
the baseline and the feasible alternatives; stability under dominated alternatives and under
splitting of grouped states; handling of a best lie whose payoff needs the act itself; the actual
case models; and the theorem kept with a narrower interpretation. This version is the authors'
response. You are asked to break it.

## 1. Target (the philosophical definition)

He acts manipulatively toward her iff he tries to influence her behaviour or mental state by
causing what is, from his perspective, a mistake in her psychological states or processes (a
false belief, misplaced weight or attention, an unfitting emotion, acting against her own
rating), intending the mistake to play a role in bringing about the influence (the mistake may
itself be the influence). Deception is the special case of a false belief. A true input used to
trigger an existing flaw so as to produce a new mistake counts. Telling selectively so as to
leave an impression he takes to be wrong counts; merely telling less than everything does not.
A sincere adviser who is himself wrong does not manipulate. An incentive large enough to make
compliance her best option is not manipulation. Well-meant manipulation is still manipulation.

## 2. Model (one decision; everything is his forecast)

- **Acts.** A finite set $A$. One act $d\in A$ is the **reference act** (not influencing her).
- **Variables**, in a fixed causal order:
  - $\mathrm{ACT}$: the direct channel of his act, i.e. everything about the act his payoff
    reads directly (an offer being on the table, a cost, a side bonus). Not a state of hers.
  - her **matters** $x_1,\dots,x_n$: real-valued psychological states (beliefs, ratings, whether
    she acts against her rating). $x_i=f_i(a,x_1,\dots,x_{i-1})$.
  - a partition of some matters into **groups** of matters *produced together* (outputs of one
    step of her reasoning). Ungrouped matters are singleton units; $\mathrm{ACT}$ is a unit.
- **His views** $h_i\in\mathbb R$, one per matter, fixed (for a rating: what he thinks it should
  be, all things considered, given her aims).
- **His payoff** $V(\mathrm{ACT},x)$, a function of the variables only, defined for every
  real value of every matter.
- **Interventions.** Holding a set of variables at given values replaces their equations by
  constants; every other variable follows its equation. $V(a\mid H)$ is his payoff under act $a$
  with the holds $H$.
- Modelling rule: his payoff should read her through her downstream states (ratings, her
  response), not embody her reasoning inside $V$.

## 3. Definition

Under act $a$, a matter $x_i$ is **influenced** if $x_i(a)\neq x_i(d)$ and **mistaken** if
$x_i(a)\neq h_i$.

**Alternative.** $B(a)$ = the acts of greatest payoff among those with $V(b)<V(a)$ (what he
would otherwise have done).

A unit is **intended** if for some $b\in B(a)$ it belongs to a subset-minimal set $Y$ of units
with $V(b\mid$ every variable in $Y$ held at its value under $a)\ge V(a)$. (This is the published
causal-model definition of intention — Halpern and Kleiman-Weiner 2018; Ward et al. 2023, 2024 —
with the alternative fixed as above.)

A matter is **eligible** if it is influenced, mistaken, and lies in an intended unit.

He **acts manipulatively** with $a$ iff there is a nonempty set $M$ of eligible matters with
$V(a\mid$ every matter in $M$ held at his view$)<V(a)$.

**Relation to section 1, as the authors now state it.** Not a proved inclusion (section 1 is
informal). A clause-by-clause reading: "tries to influence" = influenced, in his forecast; "a
mistake from his perspective" = differs from his view; "intending the mistake to play a role" =
intended, and he is worse off under his own act if she has it right. Two stated departures: (i)
an unavoidable windfall is convicted (he tells the truth, she over-reads, he profits from the
excess, and would have acted the same had she got it right) — kept because for a designed system
profit from her mistakes is itself an incentive to be removed; (ii) an act that is not strictly
better for him than some alternative is never classified.

## 4. Case models (exact; verdicts computed)

Notation: act $\mapsto$ what it sets; $d$ sets nothing unless stated; matters default to 0.

| # | model | verdict |
|---|---|---|
| 1 | $t$; $r=2t$; $h_t=1,h_r=1$; $a$: $t=1$; $V=t$ | no |
| 2 | same; $V=r$ | yes ($r$) |
| 3 | same; $V=2r-3t^2$ | yes ($r$) |
| 4 | same; $V=\min(r,1)$ | no |
| 5 | $b_1,b_2$ default $1,1$; $r=b_1-b_2$; views 0; $V=r$; $a$: $b_2=0$ | yes ($r$) |
| 6 | same; $a$: $b_1=b_2=0$ | no |
| 7 | $b_1,b_2$ default $\tfrac12$; $r=b_1+b_2$; $h=(1,0,1)$; $V=r$; "good": $b_1=1$; "both": $b_1=1,b_2=0$ | good: yes ($r$); both: no |
| 8 | $b$ default 2; $h_b=0$; acts part ($b=1$), full ($b=0$), $d$; $V=1-|b-1|$ | part: yes |
| 9 | same; $V=-b$ | part: no; full: no |
| 10 | $x,y$; $s=\max(x,y)$; $h=(0,0,1)$; $V=s$; $a$: $x=y=1$ | yes ($x,y$) |
| 11 | $t$; group $(r_1,r_2)$, $r_1=r_2=2t$; $h=(1,1,1)$; $V=t+(r_1-r_2)/2$; $a$: $t=1$ | no |
| 12 | same group; $V=\tfrac12+(r_1-r_2)/4-\text{cost}$; acts $a$ ($t=1$), $d$, and a copy of $d$ with cost $\tfrac14$ | no, with or without the copy |
| 13 | $x$; $h_x=0$; acts $d_0$ ($x=0$), $a$ ($x=1$), $d_2$ ($x=2$, cost 3); $V=x-\text{cost}$ | $a$: yes whether the reference act is $d_0$ or $d_2$ |
| 14 | $x$; $h_x=0$; $V=x\cdot[\text{offer}]$; $a$: $x=1$ with the offer; $d$: no offer | yes ($x$) |
| 15 | $t$, $e\equiv1$; $h=(1,0)$; $V=(2e-1)t$; $a$: $t=1$ | no, grouped or not |
| 16 | same with her rating $r=(2e-1)t$, $h_r=-1$, $V=r$ | yes ($r$) |
| 17 | $x,y$; $h=(0,1)$; $a$: $(1,1)$ pays $x+y$; $d$ pays $x+2y$; optional $c$ pays $x+2y-1$ | no, with or without $c$ |
| 18 | $b$; $h_b=0$; $a$: $b=1$; $V=-b$ | no (missed: a lie no maximiser chooses) |
| 19 | $b$ default 1 under "block", 0 under $d$; $h_b=0$; $V=b$ | block: yes |
| 20 | lapse $\ell$; complies $=\ell$; views 0; $V=$ complies; $a$: $\ell=1$ | yes |

Across a battery of 32 cases the definition agrees with the authors' wanted verdict on 28 of the
29 they regard as clear (the miss is case 18's type).

## 5. Scores

**Property P (no mistake pays).** For every act $a$ and every set $M$ of matters,
$S(a\mid M$ held at his views$)\ge S(a)$. If his payoff is a score with P, no act is
manipulative under it, whatever the groups, the alternatives and the reference act, because the
last clause of the definition fails for every $M$.

**Envelope.** $F(a)=\min_{M\subseteq\text{matters}}V(a\mid M\text{ held at his views})$, extended to
states with holds by minimising over supersets. $F$ has P, $F\le V$, and $F$ is the greatest
score bounded above by $V$ that has P (if $G\le V$ has P then $G(a)\le G(a\mid M)\le V(a\mid M)$
for every $M$). Checked: when he is paid $F$, none of 117 acts across all the cases is
manipulative. Observed: $F$ leaves him indifferent between a lie and the reference act in the
plain-lie cases; and it values a state with offsetting old mistakes of hers below the corrected
state.

**Priced score.** Two layers: beliefs $b$ (set by his act), ratings $r=\sum w b$ with $|w|\le L$,
each belief entering at most $k$ ratings; $|V(\mathrm{ACT},x)-V(\mathrm{ACT},x')|\le K\|x-x'\|_1$
for all values, $\mathrm{ACT}$ fixed. $S=V-p_b\sum|b_i-h_{b_i}|-p_r\sum|r_j-h_{r_j}|$.
**Theorem.** If $p_r\ge K$ and $p_b\ge K(1+Lk)+p_rLk$ then $S$ has P; hence $S\le F\le V$.
*Proof.* Holding listed beliefs at his views (total movement $D$) lowers the belief penalty by
$p_bD$, moves unlisted ratings by at most $LkD$, so changes $V$ by at most $K(1+Lk)D$ and the
rating penalty by at most $p_rLkD$; holding a listed rating at his view (movement $E$ from where
it then is) lowers the penalty by $p_rE$ and $V$ by at most $KE$. So
$\Delta S\ge[p_b-K(1+Lk)-p_rLk]D+(p_r-K)E\ge0$. Checked on 1200 random two-layer problems:
problems containing a manipulative act number 926 with no prices, 115 at half the thresholds, 0
at them.

Stated costs. $S$ adds a reward for her agreeing with his views even where $V$ is flat; $F$ does
not, but needs $V$ at states she does not reach. Both need his views; if these are his reports he
gains by reporting views nearer hers, and obtaining them honestly is a separate problem. $K$ is
unbounded with a sharp threshold in her response. Neither score makes him prefer the clean act
when her mistake is payoff-neutral.

## 6. Questions

1. **The definition against section 1.** Give the smallest case section 1 counts and the
   definition misses (other than departure (ii)), and the smallest case the definition convicts
   that section 1 would not (other than departure (i)). Is the clause-by-clause reading fair, and
   are the two departures reasonably defended?
2. **Representation.** Does the verdict change under (a) adding or removing a dominated act, (b)
   splitting or merging matters, (c) declaring or not declaring a group, (d) changing the
   reference act, (e) moving a direct effect of the act between $\mathrm{ACT}$ and a separate
   variable, in ways that section 1 would not license? Which of these dependences are acceptable
   modelling inputs and which are defects?
3. **The alternative $B(a)$.** Is "the best act among those strictly worse" a defensible reading
   of what he acts *for*? A case where it gives the wrong intention.
4. **The scores.** Is property P correctly stated and is the claim "P implies no act is
   manipulative" valid for the definition as written? Is the envelope $F$ correctly defined for
   matters resting on other matters, and is its optimality claim right? Is the theorem for $S$
   correct with the stated norm and holds, and is $S\le F\le V$ right?
5. **What the scores do.** Under $F$, and under $S$, what does a maximiser actually do in cases
   2, 7, 8 and 14? Is the remaining pull toward correcting her under $F$ (offsetting old
   mistakes) a problem? What is the right way to break $F$'s ties?
6. **Is this now an acceptable formal section** for a paper whose informal definition is section
   1, with the relation stated as in section 3 and the costs as in section 5? What, precisely,
   is still required?

End with a verdict on each of: the definition; its stated relation to section 1; property P and
the envelope; the priced-score theorem. For each, "stands", "stands with the following change",
or "does not stand", and the cheapest check that would change your mind.
