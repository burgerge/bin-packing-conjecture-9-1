import GridRoles
import Mathlib.Data.Finset.Prod

namespace Bin91
open Finset
open scoped BigOperators

theorem slot_count (b C t : ℕ) :
    (univ.filter (fun i : Slot b C => i.2.val = t)).card = if t < C then b else 0 := by
  by_cases h : t < C
  · have eq : (univ.filter (fun i : Slot b C => i.2.val = t)) =
        (univ : Finset (Fin b)) ×ˢ {⟨t,h⟩} := by
      ext ⟨v,j⟩
      simp only [mem_filter,mem_univ,true_and,mem_product,mem_singleton,Fin.ext_iff]
    simp [eq,h]
  · have eq : (univ.filter (fun i : Slot b C => i.2.val = t)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have := (mem_filter.mp hp).2
      omega
    simp [eq,h]

theorem slot_end_count (b C t : ℕ) :
    (univ.filter (fun i : Slot b C => i.2.val+1 = t)).card =
      if 1 ≤ t ∧ t ≤ C then b else 0 := by
  cases t with
  | zero => simp
  | succ t => simpa [Nat.lt_iff_add_one_le] using slot_count b C t

theorem slot_prefix (b C t : ℕ) :
    (univ.filter (fun i : Slot b C => i.2.val ≤ t)).card ≤
      (univ.filter (fun i : Slot b C => i.2.val+1 ≤ t)).card + b := by
  have inc : (univ.filter (fun i : Slot b C => i.2.val ≤ t)) ⊆
      (univ.filter (fun i : Slot b C => i.2.val+1 ≤ t)) ∪
      (univ.filter (fun i : Slot b C => i.2.val = t)) := by
    intro i hi
    simp only [mem_filter,mem_univ,true_and,mem_union] at hi ⊢
    omega
  have h := (card_le_card inc).trans (card_union_le _ _)
  rw [slot_count] at h
  split_ifs at h <;> omega

end Bin91

