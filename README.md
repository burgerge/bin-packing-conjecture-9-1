# LP-Tight Three-Item Bin Packing in Lean 4 — Refuting Conjecture 9.1 via an Unbounded Matching Deficit

English · [简体中文](README.zh-CN.md)

**Lean 4 certifies a refutation of Conjecture 9.1 of Yuan, Teng and Sun.** The conjecture asks whether a zero-total real assignment on $`3m`$ labelled items, with a fractional perfect matching on zero-sum triples, always admits at least $`m-2`$ disjoint nonpositive triples. For every natural number $`k`$, the construction gives an instance in which the largest such matching has size $`\nu_{\le0}`$ with $`\nu_{\le0}+k<m`$. Equal-valued items retain distinct labels, and strictly negative triples are allowed in the integral matching. [Original conjecture](https://hexagonmath.org/pdf/2610.00395v1#page=15) · [Lean proof](Literal91.lean)

**中文概览。** 即使满足总体积精确等于分数箱数的条件，非正和三元组的匹配缺额仍可任意大。[中文介绍](README.zh-CN.md)

## Proof and relation to earlier work

- **Lean proof.** Start from OpenAI's unbounded additive gap for the bin-packing configuration LP. An integer load grid encodes a source instance in a three-item instance. An overly large matching of nonpositive triples would decode to an integral packing that violates the source gap. The formal theorem certifies the labelled matching statement and its unbounded strengthening. Proposition 2.2 of Yuan, Teng and Sun translates the matching deficit into the additive gap in the exact-volume packing model. [Pinned source theorem](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Computability/BinPacking/Results/StructuralGap.lean) · [Grid reduction](GridTransfer.lean)
- **Connection to Doron-Arad.** His construction gives a quantitative lower bound for three-item bin packing with sizes near $`1/3`$. The additional exact-volume condition can be obtained by padding the source with labelled unit fillers and distributing their fractional use uniformly before applying his state-path construction in Lemma 2.1. The volume identity then makes the target fractional configurations full triples. The Lean route establishes unboundedness without a rate in terms of the optimum. [Doron-Arad](https://arxiv.org/html/2611.09447v1) · [Derivation and prior-work audit](审计报告.md)

## Lean verification

The kernel replay covers [`Bin91.conjecture91_literal_false`](Literal91.lean) and [`Bin91.unbounded_matching_number`](Literal91.lean). Both use the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The pinned Lean 4.34.1 project includes semantic tests for equal-valued labels, negative triples and a larger deficit. [Replay of the refutation](logs/literal-fresh.log) · [Replay of the family theorem](logs/literal-family-fresh.log) · [Upstream lock](upstream-lock.json)

~~~sh
lake exe cache get
lake build
lake env lean SemanticTests.lean
lake env lean --trust=0 Literal91.lean
lake env lean --run Replay91.lean Literal91 Bin91.conjecture91_literal_false
lake env lean --run Replay91.lean Literal91 Bin91.unbounded_matching_number
~~~

The research and formalization used AI assistance. [Citation](CITATION.cff) · [Upstream license](UPSTREAM-LICENSE)
