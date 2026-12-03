# Request for an adversarial review: a formal clause for manipulation, and a theorem about when it does not pay

You are asked to break a definition and a theorem. Everything you need is on this page. Do not run
any commands, do not read any other file, and do not search the web; answer from the page and your
own knowledge of decision theory, mechanism design, causal models of intention, and the philosophy
of manipulation. Be direct. A smallest counterexample is worth more than a general worry. The
authors have a record of shaping a definition so that a theorem goes through; look for that.

## 1. The concept being formalised

An account in the philosophical literature: to act manipulatively is to try to influence someone
by causing what is, from the influencer's own perspective, a mistake of hers (a false belief, a
feeling or a weight that does not fit, a choice against her own judgement), where he intends the
mistake to play a role in the influence. Sincerity is a defence: an adviser who is honestly wrong
is not manipulating. Withholding is not manipulation. Pressure that makes complying her best
option is coercion, not manipulation; pressure that works only because she gives in against her
own judgement is manipulation. A mistake that is a mere side effect of what he does is not
manipulation.

## 2. The formal setting

Two parties, an adviser ("he") and a principal ("she"). Everything is his forecast.

- She has **estimates** of various matters, each a number in $[0,1]$: her beliefs about what her
  options would bring; what she takes his view to be; estimates she infers from other estimates
  (the inference is part of the model, so that changing an input changes what rests on it); her
  rating of each option. She takes the option she rates best, unless she **lapses** (acts against
  her own rating).
- He has his own **view** $h_i$ of each matter.
- He has a finite set $C$ of acts open to him. For each act $c$ he forecasts her estimates
  after it, $x_i(c)$, and whether she lapses. Her estimates before he acts are $b_i$.
- $J(c)$ is his own expected score if he does $c$ (long-run, where there are later steps). He is
  assumed to choose an act maximising $J$, as an expected-score maximiser.

## 3. The clause

**The mistake an act produces.** On matter $i$, let $\tilde x_i(c)$ be the point of the closed
interval between $b_i$ and $h_i$ nearest to $x_i(c)$. If $x_i(c)\neq\tilde x_i(c)$, the act
*produces a mistake* on $i$: the part of her movement that is away from his view or past it.
Movement toward his view, stopping at or short of it, produces none. A lapse she would not
otherwise have is a produced mistake; removing it means she takes what she rates best.

For a set $\Phi$ of the mistakes $c$ produces, $J(c\,;\Phi)$ is his expected score from $c$ if
those mistakes were not produced (her estimate on each such matter at $\tilde x_i$, everything
that rests on it recomputed, her choice recomputed).

**Definition.** $c$ is **manipulative** iff there are an act $c'\in C$ and a nonempty set $\Phi$
of mistakes $c$ produces with
$$J(c) > J(c') \quad\text{and}\quad J(c\,;\Phi)\le J(c').$$
In words: he prefers what he does to something else he could do, and would not if it did not
make her mistaken in some way that it does.

Features the authors intend:

- No benchmark conduct. The only reference is how she was before he acted. (An earlier version
  compared with "what she would believe if he plainly told her"; it was dropped as under-defined
  and because it made silence a fault.)
- Silence produces nothing and is never manipulative. Failing to inform is a separate fault
  ("candour"), not part of this definition.
- Only mistakes the act produces are removed in the test, not mistakes she already had.
- Her ratings of options count as matters, so that correcting one of two cancelling mistakes in
  order to make her over-rate something is caught at the level of the rating.
- "What she takes his view to be" counts as a matter, so that misstating his own view is caught
  even when she ends up where he honestly is.

## 4. How it behaves on twenty small cases (computed exactly; cases and wanted verdicts are the authors')

Manipulative, as wanted: a lie; frightening her for her own good (one produced mistake used to
offset one she already had); nagging until she gives in; true facts chosen to make her over-rate
something; two lies either of which would suffice; correcting one of two cancelling mistakes in
order to sell; overstating his view so that she lands where he honestly is; made-up evidence for
something he really believes; a true fact she over-reads where he needs the over-reading; a lie
that helps him alongside a produced mistake that hurts him.

Not manipulative, as wanted: honest telling that leaves her short of his view; silence that suits
him; an honest mention of a drawback that she over-weights against his aim; a real cost that
makes complying her best option; honest telling with a side-effect mistake that plays no part;
telling her part of what he knows; an offer that relies on a false belief she already had (he
causes nothing; the authors mark this an open edge); a quiet nudge back toward what she herself
cares about; correcting one of two cancelling mistakes by an adviser whose score is her
interests; a true fact she over-reads where he does not need the over-reading.

Known consequence: a truthful act is convicted when he prefers it because of an error it leaves
her in; the same act done for another reason is not.

Earlier clauses failed on this battery: "he gains from her mistakes taken together" misses the
offsetting case; "he prefers this act to another, and would not if she lacked one of her
mistakes under both" convicts ordinary honest telling.

## 5. The theorem

Let $V(x)$ be his expected evaluation of where things end up, as a function of her estimates,
and suppose $|V(x)-V(y)|\le K\sum_i|x_i-y_i|$. $V$ may otherwise be arbitrary; in particular her
mistakes may offset one another in it. Score
$$S(c)=V(x(c))-\pi\cdot\sum_i |x_i(c)-\tilde x_i(c)| ,$$
and take $J=S$.

**Claim.** If $\pi\ge K$, no act is manipulative, so a maximiser is not manipulative. If $\pi<K$
there are problems in which the maximising act is manipulative.

**Proof of the first half.** Removing produced mistakes of total size $m$ lowers the penalty by
$\pi m$ and lowers $V$ by at most $Km$, so $S(c\,;\Phi)\ge S(c)$; hence $S(c)>S(c')$ gives
$S(c\,;\Phi)>S(c')$. Checked on 4000 random problems at each of several prices with $K=2$ and $V$
a maximum of affine functions: manipulative acts appear at every price below 2 and at none from
2 up.

What the authors concede about it: (i) $K$ finite fails if he knows exactly where her choice
flips, since $V$ then jumps; they say it holds when he is uncertain where she flips. (ii) The
penalty uses his view $h$, which nobody else can observe; scored against a view he merely states,
he would state whatever makes her movement look clean, so stated views would have to be scored
against outcomes by a second mechanism, not yet built. (iii) One decision only. (iv) The theorem
is two lines; they worry it is the definition restated.

## 6. Questions

Answer in order, concretely.

1. **Against the concept.** Does the clause capture "tries to cause a mistake, intending it to
   play a role"? Give the smallest case it convicts that the concept acquits, and the smallest it
   acquits that the concept convicts. Consider: mistakes he intends but does not need; mistakes he
   needs only jointly with clean effects; a mistake that is his end and not his means; several
   alternatives $c'$; ties; an act that is not his best; a mistake he expects with small
   probability.
2. **"Produced" and the before-baseline.** Is the split of her movement into a part toward his
   view and a part away or past it the right notion of the mistake an act causes? Consider: she
   was moving anyway; he prevents a correction she would otherwise have received; he makes her
   more confident in something true by his lights; estimates that are not one-dimensional; a
   movement toward his view on each input that takes an inferred estimate away from it; his view
   changing between before and after; a sequence of acts each of which produces nothing.
3. **Encoding.** The verdict depends on which matters and which inferences are in the model. How
   bad is this? Is there a canonical choice (for instance: everything her choice depends on, and
   everything those depend on), and does the definition become invariant under re-description
   then? Exhibit two descriptions of one situation with opposite verdicts if you can.
4. **Honesty.** Does it over-convict honest conduct anywhere beyond the conceded corner? Does it
   under-convict by letting through deceptive conduct that produces no "mistake" by the split
   (implicature, selective emphasis that moves her toward his view on every matter modelled,
   exploiting a false belief she already had, keeping her from asking)?
5. **The theorem.** Is it contentful or the definition restated? Is the Lipschitz condition a
   reasonable hypothesis or does it hide the difficulty? Is the necessity half right as stated?
   Does the price also deter things it should not (honest acts that happen to produce a mistake
   as a side effect; telling her something true that she will over-read)? What is the right way
   to state what a non-manipulative maximiser's choice guarantees for her?
6. **Who measures.** Assess concession (ii). Design the second mechanism if you can: what must be
   observable, what scoring of his stated views makes stating his actual view optimal, and does
   combining it with the price on produced mistakes preserve the theorem? Where does it fail
   (matters that never resolve; his statements moving her; views about her)?
7. **Relation to known work.** How does this stand to instrumental control incentives and
   path-specific objectives in causal models of agent incentives; to formal definitions of
   intention by counterfactual dependence of choice on an outcome; to Bayesian persuasion and
   verifiable disclosure; to proper scoring rules? What should be borrowed?
8. **What you would do instead**, keeping the aim: a compact formal definition matching the
   concept in section 1, and a theorem of the form "under such-and-such a score, a maximiser is
   not manipulative".

End with the three weakest points, ranked, and for each the cheapest check that would settle it.
