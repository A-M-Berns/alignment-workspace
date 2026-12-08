# The pinned library's construction, read for the existence theorem

**Standing.** A first-hand reading of the pinned checkout
`lean/.lake/packages/agentFoundations/` at commit `307119d0` (`lean/lakefile.toml`). Paths are
relative to its `LogicalInduction/`; `File.lean:n` is the line of the declaration. Read in full:
`Construction.lean`, `API.lean`, `Framework/Efficiency.lean`, `Construction/LIA.lean`. Read at
the declarations named: `Framework/Criterion.lean`, `Construction/Budgeter.lean`,
`TradingFirm.lean`, `MarketMaker.lean`, `MachineTraderEnumeration.lean`, `LIAComputation.lean`,
`Framework/Machine/SpliceMachine.lean`. Not read: the proofs under `Framework/Machine/` and
`Framework/Emission/`, `Construction/Brouwer.lean`, `LIACompiler.lean` beyond its last three
theorems. Every generality claim below is read off a declaration's binders, which the kernel
has checked; that a statement says what its name suggests is this reading. Provenance `ci-only`.

## 1. What the construction proves, and at what generality

The objects (`Framework/Criterion.lean`): `EF` (:99), `Strategy n` (:1390, a list of pairs
(feature, sentence) with every rank at most `n`), `Trader` (:1441, **a strategy for each day and
nothing else**: `strat : (n : ℕ) → Strategy n`), `DeductiveProcess` (:840, a nested sequence of
finite sets of sentences, **no computability in the type**), `PCWorld` (:739), `Trader.Exploits`
(:1472). Days are indexed from `0`.

| declaration | what it says | binders: what is arbitrary | what it needs |
|---|---|---|---|
| `fixed_point_lemma_bounded` (`MarketMaker.lean:429`), `fixed_point_lemma` (:482) | for one day-`n` strategy and a prior history, a valuation in `[0,1]`, zero off the strategy's support, at which the day's trade has value at most `0` under every payout table in `[0,1]` | any `Strategy n`, any `prior : History` | continuity of `EF.denote`; Brouwer (`Construction/Brouwer.lean:1366`) |
| `MarketMaker` (:1370), `MarketMaker_worldValue_le` (:1430) | the first rational belief state, in a fixed enumeration, at which the trade's value is at most `ε` on every Boolean table over its support | any `Strategy n`, any `past : List RationalBeliefState`, any `ε > 0` | the lemma above; exact rational evaluation |
| `marketMaker_not_exploited` (:1547) | the market built by recursion against a trader, `marketMakerHistory Tr` (:1453), is not exploited by it | **any `Trader`, any `DeductiveProcess`**; the process does not occur in the proof | the allowances `marketMakerError n = 2^{-(n+1)}` (:1424) sum below `1` |
| `BudgeterAt` (`Budgeter.lean:979`), `BudgeterAt_value_eq_of_safe_prefix` (:1278), `BudgeterAt_value_eq_of_safe` (:1295) | the budgeted day trade; it equals the raw trade in value where the raw trader stayed above `-b` in every world consistent with each stage so far | **any `DeductiveProcess`, any `Trader`**, any rational quote table agreeing with the history below day `n` | the finite scan over assignments to `budgetAtoms` (:140); nestedness of the stages |
| `budgetedTrader_netWorth_floor` (:1384) | the budgeted trader's net worth is at least `-b` in every world consistent with the day's stage | the same | the same |
| `exists_budgetedTrader_exploits` (:1440) | an exploiting trader has a budget at which its budgeted version exploits | the same | the same |
| `Trader.gate` (`TradingFirm.lean:257`), `Trader.Exploits.gate` (:308) | silencing a trader before a day keeps exploitation | any `Trader`, any history in `[0,1]`, any process | `Strategy.absBound` (:184), the syntactic bound on a strategy's value |
| `TradingFirmAt` (:520), `tradingFirmTrader_residual_floor` (:1007) | the firm's day strategy; the firm keeps the floor `-2` after any one budgeted component is removed | any `DeductiveProcess`, any history in `[0,1]` with a rational table | **the library's own enumeration**: `firmRawTrader j = (enumeratedTrader j).gate j` (:320) is written into `tradingFirmTotalBound` (:327), `tradingFirmBudgetComponents` (:471) and every lemma from :423 to :1038 |
| `trading_firm_dominance_of_covered` (:1047) | if a trader **equal to some `enumeratedTrader j`** exploits, the firm exploits | any process, any such history | the hypothesis `∃ j, enumeratedTrader j = Tr` and nothing else of the trader |
| `trading_firm_dominance` (:1085), `…_of_polyFueled` (:1100) | the same for `EfficientlyComputable Tr`, for `PolyFueledTrader Tr` | any process | coverage: `exists_enumeratedTrader_eq` (`MachineTraderEnumeration.lean:143`) |
| `liaStates` (`LIA.lean:45`), `liaHistory` (:60) | the market: day `n` is `MarketMaker` against `(TradingFirm DP).action n past` | **any `DeductiveProcess`** | — |
| `lia_no_efficient_trader_exploits` (:147) | no `EfficientlyComputable` trader exploits `liaHistory DP` relative to `DP` | **any `DeductiveProcess`**, computable or not | the trader's class: its strategy is a function of the day alone |
| `liaPrefixFromStagesAtFuel_sound` (`LIAComputation.lean:301`), `exists_liaPrefixFromStagesAtFuel` (:233), `liaStatePrefix_eq_ofFn` (:290) | the first `n` states are computed by a bounded search from a stage table `D`, and are those of any process agreeing with `D` below day `n` | any process; any table | — |
| `LIA_is_logical_inductor` (`LIACompiler.lean:3890`), `exists_logical_inductor` (:3903) | `IsLogicalInductor (liaHistory DP) DP` | — | **`ComputableDeductiveProcess DP`** (`Criterion.lean:885`): the class `IsLogicalInductor` (:2104) has the fields `marketComputable` and `processComputable` |

So the fixed point, the market maker, the three budgeter lemmas and gating hold for an arbitrary
process and an arbitrary trader. The firm and its dominance hold for an arbitrary process and for
the library's enumeration only: the restriction is the constant `enumeratedTrader`, not a
hypothesis that could be discharged otherwise. The no-exploitation theorem holds for an arbitrary
process and for traders that read the day alone. Computability of the process enters only at the
criterion class.

**How a price-reading firm is handled.** `AdaptiveTrader` (`Budgeter.lean:1490`) has
`action : (n : ℕ) → List RationalBeliefState → Strategy n`, a strategy from the rational price
prefix; `TradingFirm DP` (`TradingFirm.lean:687`) is one. `LIA.lean` defines the states by
recursion on the adaptive action, then the ordinary `liaTrader` (:77) as that action on the
realised prefix, and proves `liaStates_eq_marketMakerStates` (:93) and
`tradingFirmTrader_liaQuote_eq_liaTrader` (:126) from prefix invariance
(`TradingFirmAt_eq_of_eq_prefix`, `TradingFirm.lean:674`; `BudgeterAt_eq_of_eq_prefix`,
`Budgeter.lean:1256`). The pattern is: build the run first, freeze the realised trader, apply
`marketMaker_not_exploited` to it. It uses nothing of the firm but prefix invariance in the
quote table.

## 2. The trader class

**`EfficientlyComputable Tr`** (`Criterion.lean:2083`): there is `F : List Bool → List Bool` in
`Complexity.FP` with `strategyOfOutput n (F (unaryDay n)) = Tr.strat n` for every `n`. The input
is the day in unary (`unaryDay`, :2028) and **nothing else**: no stage, no price. The decoding is
`strategyOfTokens ∘ unRpn ∘ undigitize ∘ bitsToDigits` (:2070); a stream that does not decode, or
that has a coefficient of rank above `n`, denotes the empty strategy (`strategyOfTokens`, :1573).

**`PolyFueledTrader Tr`** (:2004): two `Nat.Partrec.Code`s, one emitting the length of the day's
digit stream and one its digits, run by Mathlib's `evaln` under one clock `a (n+1)^k + a`
(`clockedTrader`, :1994). It is a certificate: `PolyFueledTrader.toEfficientlyComputable`
(`Framework/Efficiency.lean:63`) is the one bridge, through a compiler from `evaln` to a machine;
the converse is not claimed.

**The enumeration.** `enumeratedTrader i` (`MachineTraderEnumeration.lean:61`) runs the machine
description and clock coded by `i` on the unary day. `enumeratedTrader_efficient` (:121) and
`exists_enumeratedTrader_eq` (:143) say it enumerates exactly the class.

**The feature grammar `EF`** (:99): `price φ n`, `const q` (`q` rational), `add`, `mul`, `max`,
`safeRecip a` denoting `(max 1 a)⁻¹`, and two sharing constructors `var i`, `letE value body`
(evaluate `value` once and refer to it; a free `var` denotes `0`). There is no subtraction,
minimum, division or comparison constructor: `EF.neg`, `EF.min`, `EF.listMin`
(`Budgeter.lean:307`, :310, :333) are built from `mul (const (-1))` and `max`. A quotient with a
denominator bounded below by a **rational constant** `c > 0` is
`mul (const c⁻¹) (safeRecip (mul (const c⁻¹) D))`, which denotes `(max D c)⁻¹`; a quotient whose
denominator has no constant floor known when the expression is written is not expressible, and
no continuous function unbounded on `[0,1]` prices is.

- *Denotation* `EF.denote` (:134), real-valued, and `EF.denoteRat` (:167), exact on a rational
  price table; `denote_eq_ratCast` (:195) says they agree.
- *Continuity*: `EF.continuous_denote` (:300), in the whole history, for every expression.
- *Rank* `EF.rank` (:216): the latest day whose price occurs. `EF.EFn n` (:329) is the subring of
  functions denoted by expressions of rank at most `n`.
- *Cost* `EF.cost` (:204): the node count, a shared `letE` value counted once. It is not the
  definition of efficiency; the class meters the emitted stream. `EF.serialize` (:496) is the
  flat token stream, of length between `cost` and `3·cost` (:510, :532).
- *Bound* `EF.absBound` (`TradingFirm.lean:74`): `1` for a price and for `safeRecip`, `|q|` for a
  constant, the sum for `add` **and for `max`**, the product for `mul`; sound on histories in
  `[0,1]` (`abs_denote_le`, :165). The firm's cutoff is computed from it.

## 3. The toolkit for showing a constructed trader a member

Three metering levels, each with a combinator suite, and bridges upward.

| level | class | bridge to the next |
|---|---|---|
| fuel, scalars | `PolyFueled c f` (`Framework/Emission/Computable.lean:252`), closed under `.const`, `.id`, `.pair`, `.comp`, `.prec`, `.addConst`, `.left`, `.right` | — |
| fuel, streams | `PolyTokenStream` (:937), `PolySegStream` (:2441) with `.append`, `.comp`, `.ifZero`, `.concat`, `.concatVar`, `.blocks`, and one `serialize_*` lemma per constructor of `EF` (:2570 to :2621, :3168) | `PolySegStream.exists_FP_word` (`Framework/Machine/WriteOutMachine.lean:222`); `ecTok_of_segStream` (`Computable.lean:2930`) |
| fuel, write-out | `BigTokenStream` (`Emission/WriteOut.lean:77`), `BigSpliceStream` (:356), `BigSentenceCodes` (:212), `DigitRatCodes` (:704), `RpnSentenceCodes` (`Emission/RpnSplice.lean:50`) with `.const`, `.and`, `.or`, `.imp`, `.ifZero`, `.bigAnd`, `.bigOr` | `.toMachine` for each (`WriteOutMachine.lean:354`, :513, :521, :535, :1076) |
| machine | `MachineTokenStream` (`WriteOutMachine.lean:345`), `MachineSpliceStream` (:529), `MachineSentenceCodes` (:505), `MachineRatCodes` (:1066, with `.const`, `.comp`, `.inv_of_pos`), `UnaryRuler` (`Framework/Machine/Ruler.lean:63`, the machine reading of a count, closed under `.add`, `.mul`, `.sub`, `.ifZero`, `.pair`) | the constructors below |

**The constructors one would call.** For a trader with a variable number of trades per day:
`EfficientlyComputable.ofTradeBlocksBig` (`Framework/Machine/SpliceMachine.lean:494`), which
takes a count `UnaryRuler count`, a coefficient stream
`MachineSpliceStream fun z => (f z).serialize`, a sentence family `MachineSentenceCodes φ`, and
the identity `(Tr.strat n).trades = (List.range (count n)).map fun j => (f ⟨n,j⟩, φ ⟨n,j⟩)`; its
fuel twin is `PolyFueledTrader.ofTradeBlocksBig` (`Emission/WriteOut.lean:631`). For one trade
per day, `…ofSingleTradeBlocksBig` (`SpliceMachine.lean:461`, `WriteOut.lean:593`). The general
form is `MachineSpliceStream.ec` (`SpliceMachine.lean:432`): a trader whose serialised trade list
is a machine splice stream is in the class. Coefficients are assembled with the `serialize_*`
lemmas and, for the clipped forms, `serialize_oneMinus`, `serialize_efMin`, `serialize_clip01`
(`Properties/Support/Exploitation.lean:879` to :968). Exploitation of the trader so built is
shown with `exploits_of_ge_partialSums` and its variants (`API.lean`, *Exploitation engines*).

Every class of the toolkit is a family indexed by **one natural number**, the day or a pair
coded from it, computed by one program from that number. None takes a stage or a price table as
input.

## 4. The gap to our setting

**(a) A strategy that depends on the record.** `Trader` has no argument for stages. A trader
whose day-`n` strategy is a function of the stage prefix is, once the process is fixed, an
ordinary `Trader`, and every lemma of §1 whose binders say "any `Trader`" applies to it. What is
not available for it: `EfficientlyComputable` (its input is the day alone, so a trader carrying
record constants is in the class only if those constants are a polynomial-time function of the
day); the enumeration `enumeratedTrader`; hence the firm, its dominance, `liaStates` and
`lia_no_efficient_trader_exploits` as stated. The earlier round's test traders write the settled
truth values of record atoms into their wealth expression as constants
(`CalledOffLearner.lean`, `eVal`), so they are record-dependent in this sense.

**(b) A strategy that depends on the price path.** A trader that computes on earlier prices is
not a `Trader` until the run exists. The library meets this once, for its firm, by the pattern
at the end of §1; nothing states it for a family of adaptive traders. A trader that writes
earlier prices into its strategy as `price φ m` leaves, `m < n`, and evaluates none, is an
ordinary `Trader`: its dependence on the path is inside the features.

**(c) Where the process must be computable.** `IsLogicalInductor` (`Criterion.lean:2104`) and
everything stated `[IsLogicalInductor P DP]`: the whole of `Properties/` and the lanes of
`Construction.lean`. Not: any declaration of §1 above the last row. With a record that holds an
outside coin or facts about her, the process is not computable, the criterion class has no
instance, and no theorem stated against it can be cited; the declarations that take
non-exploitation of named traders as a hypothesis are unaffected.

**(d) Where continuity in the day's prices is used.** Once: `continuous_priceAdjustment`
(`MarketMaker.lean:282`) feeds Brouwer in `fixed_point_lemma_bounded`, through
`continuous_strategyShares` (:229), for the map from the day-`n` price vector on the strategy's
support to its share demand with the prior history fixed (`strategyHistory`, :192). The
continuity asked is of the day's strategy in the day's prices. `EF.continuous_denote` gives more
than is used: joint continuity in all prices. Dependence of *which strategy is played* on the
record or on earlier prices is unconstrained, since the lemma is for one fixed `Strategy n`.

**(e) What a formalisation of our theorem would add, in the library's terms.** (1) The firm and
its dominance over an arbitrary sequence `S : ℕ → Trader`: the text of `TradingFirm.lean` :320
to :1078 with `firmRawTrader j` replaced by `(S j).gate j`, about 450 lines, every cited lemma
of `Budgeter.lean` and `MarketMaker.lean` applying as stated. (2) The recursion of `LIA.lean`
over that firm, about 100 lines, by the pattern of §1. These two give: for every process and
every sequence of traders, a market none of them exploits. (3) Prefix determination: the market
of day `n` depends on the process through its stages up to day `n` and on the traders through
their strategies up to day `n`; the library proves the first half for its own firm
(`TradingFirmAtFromStages_eq_of_eq_prefix`, `TradingFirm.lean:663`) and has no statement of the
second, because its traders are constants. (4) A type of record-aware traders with a clocked
oracle-machine semantics, and their enumeration: nothing in the library has a machine with an
oracle or a query tape; `Construction/ClockedSim.lean` simulates a fixed description on a word.
(5) The emitters of the test traders in that model, where the toolkit of §3 does not apply as
stated because its families are indexed by the day alone.
