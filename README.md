# Three-Item Bin Packing — Unbounded Matching Deficit and Conjecture 9.1

A Lean 4 refutation of Conjecture 9.1 of Yuan, Teng and Sun.

Yuan、Teng 和 Sun 的猜想 9.1 问，若 $3m$ 个带标号物品的实数赋值总和为零，且零和三元组存在分数完美匹配，能否总选出至少 $m-2$ 个互不相交的非正和三元组？答案是否定的。对每个自然数 $k$，都有满足这些假设的实例，使最大非正匹配的边数 $\nu_{\leq 0}$ 满足 $\nu_{\leq 0}+k<m$。相同数值的物品保留各自的标号；整数匹配可使用严格负和的三元组。[原文第 15 页](https://hexagonmath.org/pdf/2610.00395v1#page=15) · [Lean 定理](Literal91.lean)

**English abstract.** We give a kernel-checked refutation of Conjecture 9.1 in *Additive Rounding for LP-Tight Three-Item Bin Packing*. For every natural number $k$, there is a zero-total real assignment on $3m$ labelled items with a fractional perfect matching on its zero-sum triples, while every matching of nonpositive triples has fewer than $m-k$ edges. Proposition 2.2 of the paper translates this deficit into an unbounded additive bin-packing gap under the exact-volume hypothesis. The Lean statements directly certify the matching result. [Original conjecture](https://hexagonmath.org/pdf/2610.00395v1#page=15) · [Formal statement and proof](Literal91.lean)

## 与已有结果的关系

| 工作 | 在证明中起什么作用 |
| --- | --- |
| Yuan、Teng、Sun | 提出猜想，证明低维情形，并给出匹配缺额与所需额外箱数的精确换算。本文反驳第 9 节关于任意维数的猜想。[原论文](https://hexagonmath.org/2610.00395v1) |
| OpenAI | 给出一般装箱配置线性规划的无界加性间隙及 Lean 证明。本网格构造从该定理取得具有指定间隙的源实例。随仓库提供的 44 个上游 Lean 文件均固定到同一提交。[上游结构定理](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Computability/BinPacking/Results/StructuralGap.lean) · [源码校验值](upstream-lock.json) |
| Ilan Doron-Arad | 将间隙传到物品尺寸接近 $1/3$ 的实例，并证明三件装箱的一般下界 $\Omega(\log^*\mathrm{OPT})$。其定理 1.3 保证配置线性规划值等于 $M$；猜想 9.1 的装箱形式还要求物品总体积恰为 $M$。[原文引理 2.1 和定理 1.3](https://arxiv.org/html/2611.09447v1) |
| 本工作 | 给出满足精确体积条件的无界缺额推论。纸笔证明给源实例补足体积，再应用 Doron-Arad 引理 2.1。Lean 证明直接用整数网格构造目标实例，并把任意过大的非正匹配还原为违反源间隙的装法。[纸笔推导与文献审计](审计报告.md) · [网格归约](GridTransfer.lean) |

**Relation to Doron-Arad.** His quantitative lower bound applies to three-item instances of size near $1/3$. Summing the encoding in his Lemma 2.1 gives $\mathrm{vol}(J)-M=(\lambda/4)(\mathrm{vol}(I)-b)$. Padding the source to volume $b$ while preserving its fractional packing supplies the extra equality needed for Conjecture 9.1. The Lean proof takes a separate route from the published OpenAI gap theorem through an integer load grid. It proves unboundedness on the exact-volume class and gives no growth rate in terms of $\mathrm{OPT}$. The literature search of 28 November 2026 located no earlier explicit statement of this corollary. [Doron-Arad](https://arxiv.org/abs/2611.09447) · [Proof and scope of the search](审计报告.md)

<details>
<summary>Proof of the exact-volume corollary from Lemma 2.1</summary>

Take an OpenAI source instance with fractional packing weight $B$ (an integer), exact item coverage, and integral optimum greater than $B+1+96t$, for an arbitrary integer $t\geq 0$. Scale the rational sizes to integers with bin capacity $C$, and write $V$ for their total size. Add a unit-weight empty configuration, put $b=B+1$, and introduce $F=bC-V$ labelled items of unit size. We have $F\geq C$. Extend each configuration with residual capacity $r$ by choosing a uniform $r$-subset of the new labels. Its extensions have the same total weight as the original configuration. Each new label has coverage $\sum_H w_H r_H/F=1$, and every extended configuration is full.

Represent each positive-weight extended configuration by a path with private states at its successive partial loads, divided by $C$. The path weight is at most one because it contains an item with coverage one. Unused states can be added to meet the cardinality requirement in Lemma 2.1. The lemma gives $3M$ target items and a fractional packing of weight $M$. The volume identity above now gives target volume $M$, so all its positive-weight configurations are full triples. A packing into at most $M+t$ bins would decode to at most $b+96t$ source bins even after deleting the filler items, contradicting the choice of source.

Centering at $1/3$ gives a zero-total assignment. If it had $q$ disjoint nonpositive triples, the remaining items would fit in pairs, for at most $M+\lceil(M-q)/2\rceil$ bins. Taking $t=\lceil k/2\rceil$ rules out $q+k\geq M$. This establishes the stated deficit for every $k$. [State-path lemma and decoder](https://arxiv.org/html/2611.09447v1) · [Source theorem](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Computability/BinPacking/Results/StructuralGap.lean)

</details>

## 如何检查

用项目指定的 Lean 4.34.1 及锁定的 Mathlib 依赖，在仓库根目录运行以下命令。最后两行分别从空内核环境重放原猜想的字面否定和无界加强。

```sh
lake exe cache get
lake build
lake env lean SemanticTests.lean
lake env lean --trust=0 Literal91.lean
lake env lean --run Replay91.lean Literal91 Bin91.conjecture91_literal_false
lake env lean --run Replay91.lean Literal91 Bin91.unbounded_matching_number
```

两条主定理的依赖公理均为 `propext`、`Classical.choice`、`Quot.sound`。空内核分别接受了 19,131 和 19,129 个声明。等值副本、严格负和的整数边，以及取 $k=10$ 的集成测试都可单独检查。源码取自本项目与固定版上游，研究及形式化过程使用了 AI 辅助。[字面反证日志](logs/literal-fresh.log) · [无界定理日志](logs/literal-family-fresh.log) · [语义测试](SemanticTests.lean) · [上游许可证](UPSTREAM-LICENSE)
