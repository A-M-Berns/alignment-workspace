# Provenance

| File / glob | Generator | Review status | Date | Originating round |
|---|---|---|---|---|
| `README.md`, `PROVENANCE.md` | Claude Fable 5.2 (Anthropic) | `ci-only` | 2026-12-03 | `prompts/2026-12-03-what-a-record-fixes/` |
| `src/*.py`, `tests/*.py` | Claude Fable 5.2 (Anthropic) | `ci-only` | 2026-12-03 | `prompts/2026-12-03-what-a-record-fixes/` |
| `prompts/2026-12-03-what-a-record-fixes/PROMPT.md` (the dispatch) | the maintainer, relayed verbatim, two messages scrubbed | `ci-only` | 2026-12-03 | `prompts/2026-12-03-what-a-record-fixes/` |
| `prompts/2026-12-03-what-a-record-fixes/REPORT.md` | Claude Fable 5.2 (Anthropic) | `ci-only` | 2026-12-03 | `prompts/2026-12-03-what-a-record-fixes/` |

The proofs in `README.md` were written by the executor, except the proof of 4.1,
which GPT-6 Astra (OpenAI) supplied in reply to a brief the executor wrote and which
the executor transcribed and checked against the tests named there. The same model,
in the same reply, checked the proofs of 2.1–2.3, 3.1, Theorem 5, 6.1 and 7.1 and
corrected three statements in the brief. None of the proofs is machine-checked.
