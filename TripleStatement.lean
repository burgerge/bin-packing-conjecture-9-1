import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

namespace Bin91
open Finset
open scoped BigOperators

/-- 零和三元组上的非负分数完美匹配。每个顶点是一个独立副本。 -/
def ZeroFractional {V : Type*} [Fintype V] [DecidableEq V] (a : V → ℝ) : Prop :=
  ∃ w : Finset V → ℝ, (∀ e, 0 ≤ w e) ∧
    (∀ e, w e ≠ 0 → e.card = 3 ∧ ∑ v ∈ e, a v = 0) ∧
    ∀ v, (∑ e : Finset V, if v ∈ e then w e else 0) = 1

/-- 原题允许任意非正三元组，两条选中边不能共用一个标号。 -/
def NonposMatching {V : Type*} [DecidableEq V] (a : V → ℝ) (F : Finset (Finset V)) : Prop :=
  (∀ e ∈ F, e.card = 3 ∧ ∑ v ∈ e, a v ≤ 0) ∧ ((F : Set (Finset V)).PairwiseDisjoint id)

/-- 原文第 9.1 号猜想。存在一个足够大的匹配等价于最大匹配数满足同一下界。 -/
def Conjecture91 : Prop :=
  ∀ (m : ℕ) (_ : 0 < m) (a : Fin (3*m) → ℝ), (∑ v, a v) = 0 → ZeroFractional a →
    ∃ F, NonposMatching a F ∧ m ≤ F.card + 2

/-- 将重复出现的带权三元组按顶点集合汇总为原题逐边定义的权重。 -/
theorem fractional_of_columns {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (a : V → ℝ) (edge : E → Finset V) (w : E → ℝ) (pos : ∀ e, 0 ≤ w e)
    (valid : ∀ e, w e ≠ 0 → (edge e).card = 3 ∧ ∑ v ∈ edge e, a v = 0)
    (marg : ∀ v, (∑ e, if v ∈ edge e then w e else 0) = 1) : ZeroFractional a := by
  classical
  let W (s : Finset V) := ∑ e, if edge e = s then w e else 0
  refine ⟨W, fun s => sum_nonneg (fun i _ => by split_ifs <;> simp [pos]), ?_, ?_⟩
  · intro s hs
    by_contra hn
    apply hs
    apply sum_eq_zero
    intro i _
    split_ifs with h
    · by_contra hnw
      exact hn (h ▸ valid i hnw)
    · rfl
  · intro v
    simp only [W]
    have dist (s : Finset V) : (if v ∈ s then ∑ e, (if edge e = s then w e else 0) else 0) =
        ∑ e, if v ∈ s then (if edge e = s then w e else 0) else 0 := by
      by_cases h : v ∈ s <;> simp [h]
    simp_rw [dist]
    rw [Finset.sum_comm]
    calc
      _ = ∑ e, if v ∈ edge e then w e else 0 := by
       apply Finset.sum_congr rfl
       intro e _
       rw [Finset.sum_eq_single (edge e)]
       · simp
       · intro s _ hs
         simp [Ne.symm hs]
       · simp
      _ = 1 := marg v

/-- 总赋值为零可由逐副本覆盖与每个正权列恰满再次独立推出。 -/
theorem fractional_total {V : Type*} [Fintype V] [DecidableEq V] {a : V → ℝ}
    (h : ZeroFractional a) : ∑ v, a v = 0 := by
  classical
  obtain ⟨w,_,hv,hm⟩ := h
  calc
    ∑ v, a v = ∑ v, (∑ e : Finset V, if v ∈ e then w e else 0) * a v := by
      simp [hm]
    _ = ∑ e : Finset V, w e * ∑ v ∈ e, a v := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro e _
      rw [Finset.mul_sum]
      simp [ite_mul]
    _ = 0 := sum_eq_zero (fun e _ => by
      by_cases hz : w e = 0
      · simp [hz]
      · simp [(hv e hz).2])

#print axioms fractional_of_columns
#print axioms fractional_total
end Bin91

