import GridLayout
import TripleLift
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Count

namespace Bin91
open Finset
open scoped BigOperators
noncomputable section
variable {I : Type*}

def extra (d : I → ℕ) : Option I → ℕ := Option.elim' 0 d
def mass (d : I → ℕ) (h : Finset I) := ∑ i ∈ h, (d i + 1)

def blocks (d : I → ℕ) (C : ℕ) (h : Finset I) : List (Option I) :=
  h.toList.map some ++ List.replicate (C-mass d h) none

def col (d : I → ℕ) (C : ℕ) (h : Finset I) := layout (extra d) 0 (blocks d C h)

theorem extent_blocks (d : I → ℕ) (C : ℕ) (h : Finset I) (bound : mass d h ≤ C) :
    extent (extra d) (blocks d C h) = C := by
  simp [extent, blocks, extra, Function.comp_def, mass] at *
  omega

theorem count_some_item {T : Type*} [BEq T] [LawfulBEq T] (d : T → ℕ) (s : ℕ) (xs : List T) (k : T) :
    ((layout d s xs).map Arc.item).count (some k) = xs.count k := by
  induction xs generalizing s with
  | nil => simp [layout]
  | cons x xs ih =>
    by_cases h : x = k <;> simp [layout, block, ih, List.map_map, Function.comp_def, List.count_replicate,h]

theorem count_idle {T : Type*} [BEq T] [LawfulBEq T] (d : T → ℕ) (s : ℕ) (xs : List T) :
    ((layout d s xs).map Arc.item).count none = (xs.map d).sum := by
  induction xs generalizing s with
  | nil => simp [layout]
  | cons x xs ih =>
    simp [layout, block, ih, List.map_map, Function.comp_def]

theorem col_row_count (d : I → ℕ) (C : ℕ) (h : Finset I) (bound : mass d h ≤ C) (i : ℕ) :
    ((col d C h).map Arc.left).count i = if i < C then 1 else 0 := by
  rw [col,layout_left,extent_blocks d C h bound]
  simp

theorem col_end_count (d : I → ℕ) (C : ℕ) (h : Finset I) (bound : mass d h ≤ C) (i : ℕ) :
    ((col d C h).map Arc.right).count i = if 1 ≤ i ∧ i ≤ C then 1 else 0 := by
  rw [col,(layout_right (extra d) 0 (blocks d C h)).count_eq i,extent_blocks d C h bound]
  simp only [Nat.zero_add,List.count_range_1',Nat.one_le_iff_ne_zero]
  split_ifs <;> omega

theorem col_original [DecidableEq I] (d : I → ℕ) (C : ℕ) (h : Finset I) (i : I) :
    ((col d C h).map Arc.item).count (some (some i)) = if i ∈ h then 1 else 0 := by
  rw [col,count_some_item]
  simp [blocks, List.count_replicate, List.count_map_of_injective _ some (Option.some_injective I), h.nodup_toList.count]

theorem col_unit [DecidableEq I] (d : I → ℕ) (C : ℕ) (h : Finset I) :
    ((col d C h).map Arc.item).count (some none) = C - mass d h := by
  rw [col,count_some_item]
  simp [blocks, List.count_eq_zero_of_not_mem]

theorem col_idle [DecidableEq I] (d : I → ℕ) (C : ℕ) (h : Finset I) :
    ((col d C h).map Arc.item).count none = ∑ i ∈ h, d i := by
  rw [col,count_idle]
  simp [blocks, extra, Function.comp_def]

/-- 按物理位置求和与按多重集条目计数相同，重复列不会丢失。 -/
theorem count_positions {T X : Type*} [BEq X] [LawfulBEq X] [DecidableEq X] (xs : List T) (f : T → X) (x : X) (w : ℝ) :
    (∑ j : Fin xs.length, if f xs[j] = x then w else 0) = ((xs.map f).count x : ℝ)*w := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    change (∑ j : Fin (xs.length+1), if f ((a :: xs)[j.val]) = x then w else 0) = _
    rw [Fin.sum_univ_succ]
    simp only [List.getElem_cons_zero,Fin.val_zero,Fin.val_succ,List.getElem_cons_succ]
    change (if f a = x then w else 0) + (∑ j : Fin xs.length, if f xs[j] = x then w else 0) = _
    rw [ih]
    by_cases ha : f a = x <;> simp [ha, add_mul, add_comm]

#print axioms col_row_count
#print axioms col_end_count
#print axioms col_original
#print axioms col_unit
#print axioms col_idle
#print axioms count_positions
end
end Bin91

