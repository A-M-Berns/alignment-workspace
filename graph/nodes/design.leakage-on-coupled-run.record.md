---
id: design.leakage-on-coupled-run.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.LeakageHarm.sound_on_coupled_run
hypotheses: unread
size: S
size_reason: "one declaration against the registry"
version: 1
author: "@claude-fable-5-2"
registry_id: design.leakage-on-coupled-run
---
## Statement
The declaration Workspace.Deference.Contrib.LeakageHarm.sound_on_coupled_run is accepted by the Lean kernel in the repository's Lean library.

## Source
projects/normativity/CLAIMS.md, entry `design.leakage-on-coupled-run` (class lean-proved, status active, origin round 2027-01-02-conduct-window-and-her-act; answers item 235).
Documentation: verification: projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/LEAKAGE.md; context: projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/STATEMENT.md.
The signature of `Workspace.Deference.Contrib.LeakageHarm.sound_on_coupled_run` (theorem) in lean/Workspace/Deference/Contrib/LeakageHarm.lean, verbatim, binders included (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    {A : Type*} [Fintype A] [DecidableEq A]
        (Tm : DeductiveProcess → A → TBet) (W : DeductiveProcess → A → ℕ → EF)
        (hW : ∀ DP c k, (W DP c k).rank ≤ (Tm DP c).d k)
        (R : ℕ → DeductiveProcess → Trader) (hR : Causal R)
        (hlist : ∀ DP c up j ε, ∃ i,
          R i DP = (wacct ((Tm DP c).acct up j) (W DP c) (hW DP c)).trader ε)
        (D₀ : Finset Sentence) (E : ℕ → (ℕ → Finset Sentence) → Valuation → Finset Sentence)
        (hE : ∀ (n : ℕ) (D D' : ℕ → Finset Sentence), (∀ m ≤ n, D m = D' m) → E n D = E n D')
        (s : DeductiveProcess → ℕ → Bool) (cell : DeductiveProcess → ℕ → A)
        (hset : ∀ DP : DeductiveProcess, DP.D 0 = D₀ →
          (∀ n, DP.D (n + 1) = DP.D n ∪ E n DP.D (marketOf R DP n)) →
          (∀ c, (Tm DP c).Hyp (marketOf R DP) DP) ∧
            (∀ c k, (Tm DP c).r k = true ↔ (s DP k = true ∧ cell DP k = c)) ∧
            ∀ c k, 0 ≤ (W DP c k).denote (marketOf R DP) ∧
              (W DP c k).denote (marketOf R DP) ≤ 1)
        (pc Qc tc : A → ℝ) :
        ∃ DP : DeductiveProcess, DP.D 0 = D₀ ∧
          (∀ n, DP.D (n + 1) = DP.D n ∪ E n DP.D (marketOf R DP n)) ∧
          SubLin
            (fun k => ι (s DP) k *
              (|hsw (pc (cell DP k)) (Qc (cell DP k)) (tc (cell DP k))| *
                (W DP (cell DP k) k).denote (marketOf R DP)))
            (fun k => ι (s DP) k *
                (-((W DP (cell DP k) k).denote (marketOf R DP) *
                    hsw (pc (cell DP k)) (Qc (cell DP k)) (tc (cell DP k))) *
                  ((Tm DP (cell DP k)).Ym k - tc (cell DP k))) -
              ι (s DP) k * ((W DP (cell DP k) k).denote (marketOf R DP) *
                lk (pc (cell DP k)) (Qc (cell DP k))
                  ((Tm DP (cell DP k)).forecast (marketOf R DP) k)))
