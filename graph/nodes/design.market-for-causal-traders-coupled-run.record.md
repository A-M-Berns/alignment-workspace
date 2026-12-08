---
id: design.market-for-causal-traders-coupled-run.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.FirmOverTraders.exists_coupled_run
hypotheses: unread
size: S
size_reason: "one declaration against the registry"
version: 1
author: "@claude-fable-5-2"
registry_id: design.market-for-causal-traders-coupled-run
---
## Statement
The declaration Workspace.Deference.Contrib.FirmOverTraders.exists_coupled_run is accepted by the Lean kernel in the repository's Lean library.

## Source
projects/normativity/CLAIMS.md, entry `design.market-for-causal-traders-coupled-run` (class lean-proved, status active, origin round 2026-12-07-existence; answers item 91).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-07-existence/MEMBERSHIP.md; context: projects/normativity/legitimacy/rounds/2026-12-07-existence/LIBRARY.md.
The signature of `Workspace.Deference.Contrib.FirmOverTraders.exists_coupled_run` (theorem) in lean/Workspace/Deference/Contrib/FirmOverTraders.lean, verbatim, binders included (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    {R : ℕ → DeductiveProcess → Trader} (hR : Causal R)
        (D₀ : Finset Sentence) (E : ℕ → (ℕ → Finset Sentence) → Valuation → Finset Sentence)
        (hE : ∀ (n : ℕ) (D D' : ℕ → Finset Sentence), (∀ m ≤ n, D m = D' m) → E n D = E n D') :
        ∃ DP : DeductiveProcess, DP.D 0 = D₀ ∧
          (∀ n, DP.D (n + 1) = DP.D n ∪ E n DP.D (marketOf R DP n)) ∧
          ∀ j, ¬ (R j DP).Exploits (marketOf R DP) DP
