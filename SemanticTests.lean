import Conjecture91
import Mathlib.Tactic.FinCases

namespace Bin91.Tests
open Finset
open scoped BigOperators

/-- 三个标号即使同值，仍能组成权重为一的三元组。 -/
theorem equal_labels : ZeroFractional (fun _ : Fin 3 => (0 : ℝ)) := by
  apply fractional_of_columns _ (fun _ : Unit => (univ : Finset (Fin 3))) (fun _ => 1)
  · intro _; norm_num
  · intro _ _; simp
  · intro v; simp

/-- 含严格负和的边允许出现在整数匹配中。 -/
theorem negative_edge : NonposMatching (fun _ : Fin 3 => (-1 : ℝ)) {univ} := by
  constructor
  · intro e he
    have := mem_singleton.mp he
    subst e
    norm_num
  · simp

/-- 同一件物品不能为非零赋值的全负实例伪造零和分数覆盖。 -/
theorem negative_no_fractional : ¬ ZeroFractional (fun _ : Fin 3 => (-1 : ℝ)) := by
  intro h
  have hh := fractional_total h
  norm_num at hh

/-- 集成检验严格测试原题的加二及任意更大的缺额。 -/
example : ¬ Conjecture91 := conjecture91_false
example : ∃ m : ℕ, 0 < m ∧ ∃ a : Fin (3*m) → ℝ, (∑ v, a v) = 0 ∧ ZeroFractional a ∧
    ∀ F, NonposMatching a F → F.card+10 < m := unbounded_deficit 10

end Bin91.Tests

