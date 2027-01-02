# Provenance — one price across books

The dispatch was written by a Claude Fable 5.2 (Anthropic) session with the maintainer and is kept verbatim as
`prompts/2027-01-02-one-price-across-books/PROMPT.md`; the correcting pass has its dispatch, by the same kind of session, verbatim as `PROMPT-followup.md`
beside it. The executor of both is Claude Fable 5.2 (Anthropic); no outside model contacted. The correcting pass used five reading subagents of the
same model to open the sources of `RELATED.md`.

| file | generator | review status | date | round |
|---|---|---|---|---|
| `STATEMENT.md` | Claude Fable 5.2 (Anthropic), executor; prompt author Claude Fable 5.2 (Anthropic). The dispatch gives the maintainer's rulings, three adopted items, the definition of mistake-inducing conduct, the static form, the identity, a sketch of the assembled bound and the readings of sincerity and pressure, each stated there as not established; each was re-derived. The executor's: the order within an occasion and the menu per conduct; the stake read from the grid; live cells and Lemma N; the two forms of Theorem T with the constant of the mismatch and the normalisations; the table of hypotheses and its instances; the instances for the timing condition, the partial lie, a principal who stops short and forecasts of his that are wrong; the policy of §6; Proposition M; the comparison with the merged results. The correcting pass: eleven items of an outside correctness review, relayed by the dispatch, each re-derived; the two readings of the silence question as the dispatch states them | `ci-only`; an outside correctness review read it before the correcting pass, not the Lean | 2027-01-02 | `prompts/2027-01-02-one-price-across-books/` |
| `PROOFS.md` | Claude Fable 5.2 (Anthropic), executor; every proof and the matching to the Lean declarations written by the executor from the Lean files as read | `ci-only`; read by the same outside review | 2027-01-02 | `prompts/2027-01-02-one-price-across-books/` |
| `run.py`, `tests/run.py` | Claude Fable 5.2 (Anthropic), executor; the instances of the dispatch's §2.3 and §2.5 re-derived; the rest the executor's | `ci-only` | 2027-01-02 | `prompts/2027-01-02-one-price-across-books/` |
| `RELATED.md` | Claude Fable 5.2 (Anthropic), executor; the sections of the book on the mistake account and what they say are the dispatch's, checked against the book by the dispatching session and not by the executor; the list of other works is the dispatch's, each opened on 2027-01-02 by a reading subagent through a fetch tool that relays an extract, to the extent the note marks | `ci-only` | 2027-01-02 | `prompts/2027-01-02-one-price-across-books/` |
| `ONE-PAGE.md` | Claude Fable 5.2 (Anthropic), executor; prompt author Claude Fable 5.2 (Anthropic), whose dispatch fixes its order and length | `ci-only` | 2027-01-02 | `prompts/2027-01-02-one-price-across-books/` |
| `README.md`, `CURRENT.md` | Claude Fable 5.2 (Anthropic), executor; prompt author Claude Fable 5.2 (Anthropic) | `ci-only` | 2027-01-02 | `prompts/2027-01-02-one-price-across-books/` |

The Lean file of the round, `lean/Workspace/Deference/Contrib/OnePriceAcrossBooks.lean`, has its row in `PROVENANCE.md` of that directory.
