# One price across books

Round `2027-01-02-one-price-across-books`: a short statement, proofs on paper with exact checks, and Lean for the assembly. It rests on the Lean
files `CalledOffLearner.lean` and `WeightedBet.lean` of the round `2026-12-05-two-inductor-representation`, on `FirmOverTraders.lean` and the
membership note of `2026-12-07-existence`, on the gap coordinate of `2026-12-30-advised-judgment-and-act` and on the reading of her price and the
marked blank of `2026-12-25-nonmanipulation-statement`; it edits none of their files. It filed items 229 (answered by it), 230 and 231; items 221
and 224 are in line with it.

**`STATEMENT.md` is the result** (at most 280 lines): a small market in which the principal's price is read before and after the adviser's
conduct and his conditional forecasts are quoted before she responds (§1); the definition in three clauses, each with what it is a property of,
when it is checked, an instance it charges and one it admits (§2); the identity and the transfer bound for any record (§3); Theorem T in two
forms, for any principal with her residual a statistic of the record, and for a principal whose market the witness traders do not exploit, with
one table of hypotheses and the normalisations (§4); the static form and the instances (§5); non-vacuity (§6); the relation to the merged results
(§7); what is not claimed (§8). **`PROOFS.md`** proves every statement marked as proved here and matches the small market to the hypotheses of the
Lean declarations. **`RELATED.md`** reads the mistake account, the nearest work and four background families against the statement, each work marked with what was opened of it. **`ONE-PAGE.md`** is the statement on one page for a reader outside the repository. `CURRENT.md` says where each part
stands. The report is under `prompts/2027-01-02-one-price-across-books/`. All names are provisional.

**Rerun.** `python3 run.py` (exact rationals, standard library; `--json` for the computed numbers); `python3 tests/run.py` runs it. The Lean:
`lean/Workspace/Deference/Contrib/OnePriceAcrossBooks.lean`, built and audited by the `lean` job; its registered declaration is
`Workspace.Deference.Contrib.OnePriceAcrossBooks.one_price` (`design.one-price-transfer-bound` in `projects/normativity/CLAIMS.md`).
