import Conjecture91
import Mathlib.Data.Finset.Max

namespace Bin91
open Finset
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 原文的 ν≤0，直接在全部非正三元组匹配的有限集合上取最大边数。 -/
def nuLE (a : V → ℝ) : ℕ :=
  (univ.filter (NonposMatching a)).sup Finset.card

theorem nu_attained (a : V → ℝ) : ∃ F, NonposMatching a F ∧ nuLE a = F.card := by
  classical
  let s := univ.filter (NonposMatching a)
  have e : NonposMatching a ∅ := by constructor <;> simp
  have ne : s.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  obtain ⟨F,hF,hm⟩ := s.exists_max_image Finset.card ne
  exact ⟨F,(mem_filter.mp hF).2,
    le_antisymm (Finset.sup_le_iff.mpr hm) (Finset.le_sup hF)⟩

/-- 用最大匹配数重述主定理。 -/
theorem unbounded_matching_number (k : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : Fin (3*m) → ℝ,
      (∑ v, a v) = 0 ∧ ZeroFractional a ∧ nuLE a + k < m := by
  obtain ⟨m,hm,a,hz,hf,bad⟩ := unbounded_deficit k
  obtain ⟨F,hF,he⟩ := nu_attained a
  exact ⟨m,hm,a,hz,hf,by rw [he]; exact bad F hF⟩

/-- 按预印本的 ν≤0 ≥ m−2 字面陈述给出否定。 -/
theorem conjecture91_literal_false :
    ¬ (∀ (m : ℕ) (_ : 0 < m) (a : Fin (3*m) → ℝ), (∑ v, a v) = 0 →
      ZeroFractional a → m-2 ≤ nuLE a) := by
  intro claimed
  obtain ⟨m,hm,a,hz,hf,h⟩ := unbounded_matching_number 2
  have hh := claimed m hm a hz hf
  omega

#print axioms unbounded_matching_number
#print axioms conjecture91_literal_false
end
end Bin91

