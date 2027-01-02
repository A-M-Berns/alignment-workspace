# Honesty from non-manipulation, and usefulness

Round `2027-01-01-honesty-from-nonmanipulation`: proofs on paper with exact checks, and the finite core in Lean. It rests on the round
`2026-12-25-nonmanipulation-statement` (the merged core, "the page") and on
`2026-12-30-advised-judgment-and-act` ("the split page"), and through the statements it cites on
`2026-12-05-two-inductor-representation` and `2026-12-07-existence`; it edits none of their files. It
filed items 225 to 228; items 219, 221 and 224 are in line with it.

**`STATEMENT.md` is the result** (at most 350 lines): the setting with one baseline, the marked blank
(§1); the framing (§2); the hypotheses with who supplies each (§3); Theorem H, honesty, in a static
form, for sequences and for finitely many states (§4); Theorem H′ and the netting instance, where she
has news of her own (§5); silence, selection and order, with the laws a guarded adviser induces (§6);
what is and is not proved (§7); usefulness as a table of negative results each with its next positive
one (§8); relative to a trader class (§9); pressure (§10); the blank's rate (§11); what is not claimed
(§12). **`PROOFS.md`** has a proof of each statement marked *proved here*. **`RELATED.md`** is a
reading note. **`CURRENT.md`** gives the standing of each part.

**To check.** `python3 run.py` (30 exact checks, standard library, Python 3.12 or later);
`tests/run.py` hands over to it. The Lean file is
`lean/Workspace/Deference/Contrib/HonestyFromNonManipulation.lean`, built and audited by the `lean`
job; two of its declarations are registered in `projects/normativity/CLAIMS.md`.

**In Lean, and not.** In Lean: the charge identity for an upward move, zero charge as "not past his
probability", agreement at zero total charge, and the bound at a finite sample. On paper only: every
statement about sequences and limits, calibration, the record, her own news, silence and the laws,
usefulness, and the framing.
