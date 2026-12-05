# Provenance

| File / glob | Generator | Review status | Date | Originating round |
|---|---|---|---|---|
| `README.md`, `PROVENANCE.md` | Claude Fable 5.2 (Anthropic) | `ci-only` | 2026-12-04 | `prompts/2026-12-04-from-a-record-to-a-reward/` |
| `src/*.py`, `tests/*.py`, `exploration/*.py` | Claude Fable 5.2 (Anthropic) | `ci-only` | 2026-12-04 | `prompts/2026-12-04-from-a-record-to-a-reward/` |
| `prompts/2026-12-04-from-a-record-to-a-reward/PROMPT.md` (the dispatch) | the maintainer, relayed verbatim | `ci-only` | 2026-12-04 | `prompts/2026-12-04-from-a-record-to-a-reward/` |
| `prompts/2026-12-04-from-a-record-to-a-reward/REPORT.md` | Claude Fable 5.2 (Anthropic) | `ci-only` | 2026-12-04 | `prompts/2026-12-04-from-a-record-to-a-reward/` |

The statement of Theorem 3 was proposed as a conjecture by GPT-6 Astra (OpenAI) in
reply to a brief the executor wrote; the proof for almost every pair of discounts
was the executor's. A second reply from the same model checked that proof and
supplied the point that proves the theorem for every pair of discounts, the two
examples closing 3.1, and the content of 3.2; the executor rederived each and wrote
the tests. The first reply
supplied the examples behind 3.1(c), the first and third limits of §5, the
measurement-noise limit of §4, and the conditions listed under the second item of
*What is not shown*, and checked the proof of 5.1. None of the proofs is
machine-checked.
