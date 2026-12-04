# LP 紧三件装箱的 Lean 4 证明：以无界匹配缺额反驳猜想 9.1

[English](README.md) · 简体中文

Yuan、Teng 和 Sun 的猜想 9.1 问，若 $`3m`$ 个带标号物品的实数赋值总和为零，且零和三元组有分数完美匹配，是否总能选出至少 $`m-2`$ 个互不相交的非正和三元组。本工作在 Lean 4 中证明，对任意自然数 $`k`$ 都有满足这些假设的实例，其最大非正和匹配 $`\nu_{\le0}`$ 满足 $`\nu_{\le0}+k<m`$。相同数值的物品分别保留标号，整数匹配允许使用严格负和的三元组。 [原文猜想](https://hexagonmath.org/pdf/2610.00395v1#page=15) · [Lean 定理](Literal91.lean)

## 证明思路与文献关系

- **Lean 证明。** 从 OpenAI 的一般配置 LP 无界加性间隙取得源实例，以整数负载网格将其编码为三件装箱。任意过大的非正和三元组匹配都可解码为比源间隙允许的更紧的整数装法。Yuan、Teng 和 Sun 的命题 2.2 将匹配缺额换算成精确体积模型中的额外箱数。 [上游定理](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Computability/BinPacking/Results/StructuralGap.lean) · [网格归约](GridTransfer.lean)
- **与 Doron-Arad 的关系。** 其归约研究尺寸接近 $`1/3`$ 的三件装箱。本工作的纸笔推论在应用其状态路径构造前加入带标号的单位填充物，并均匀分配其分数用量。这样使目标总体积恰好等于分数箱数。Lean 定理证明缺额无界，其陈述给出的是存在性。 [Doron-Arad 原文](https://arxiv.org/html/2611.09447v1) · [完整推导与查新](审计报告.md)

## 验证范围

原猜想的字面反证及无界加强均通过 Lean 内核重放。依赖为 `propext`、`Classical.choice` 和 `Quot.sound`。 [反证日志](logs/literal-fresh.log) · [无界定理日志](logs/literal-family-fresh.log) · [复现命令](README.md#lean-verification)
