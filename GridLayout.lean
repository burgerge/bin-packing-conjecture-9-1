import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Card

namespace Bin91
open List

/-- 每条弧有左端坐标、右端坐标与实际物品或空步的标号。 -/
structure Arc (T : Type*) where
  left : ℕ
  right : ℕ
  item : Option T

def block {T : Type*} (s n : ℕ) (x : T) : List (Arc T) :=
  ⟨s,s+n+1,some x⟩ :: (List.range' (s+1) n).map (fun t => ⟨t,t,none⟩)

/-- 每件实体至少有一单位长，d 是实体长度减一。 -/
def layout {T : Type*} (d : T → ℕ) (s : ℕ) : List T → List (Arc T)
  | [] => []
  | x :: xs => block s (d x) x ++ layout d (s + (d x + 1)) xs

def extent {T : Type*} (d : T → ℕ) (xs : List T) := (xs.map (fun x => d x + 1)).sum

theorem block_left {T : Type*} (s n : ℕ) (x : T) :
    (block s n x).map Arc.left = List.range' s (n+1) := by
  simp [block, List.range'_succ, List.map_map, Function.comp_def]

theorem block_right {T : Type*} (s n : ℕ) (x : T) :
    ((block s n x).map Arc.right).Perm (List.range' (s+1) (n+1)) := by
  have he : List.range' (s+1) (n+1) = List.range' (s+1) n ++ [s+n+1] := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (@List.range'_append (s+1) n 1 1).symm
  rw [he]
  simpa [block, List.map_map, Function.comp_def] using
    (List.perm_append_singleton (l := List.range' (s+1) n) (a := s+n+1)).symm

theorem layout_left {T : Type*} (d : T → ℕ) (s : ℕ) (xs : List T) :
    (layout d s xs).map Arc.left = List.range' s (extent d xs) := by
  induction xs generalizing s with
  | nil => simp [layout,extent]
  | cons x xs ih =>
    rw [layout, List.map_append, block_left, ih]
    simp [extent]

theorem layout_right {T : Type*} (d : T → ℕ) (s : ℕ) (xs : List T) :
    ((layout d s xs).map Arc.right).Perm (List.range' (s+1) (extent d xs)) := by
  induction xs generalizing s with
  | nil => simp [layout,extent]
  | cons x xs ih =>
    rw [layout, List.map_append]
    have hp := (block_right s (d x) x).append (ih (s+(d x+1)))
    have he := @List.range'_append (s+1) (d x+1) (extent d xs) 1
    simp only [one_mul] at he
    change _ ~ List.range' (s+1) ((d x+1)+extent d xs)
    rw [← he, show s+1+(d x+1) = s+(d x+1)+1 by omega]
    exact hp

theorem layout_items {T : Type*} (d : T → ℕ) (s : ℕ) (xs : List T) :
    (layout d s xs).filterMap Arc.item = xs := by
  induction xs generalizing s with
  | nil => simp [layout]
  | cons x xs ih => simp [layout, block, ih, List.filterMap_map]

theorem layout_exact {T : Type*} (d : T → ℕ) (s : ℕ) (xs : List T) (e : Arc T)
    (h : e ∈ layout d s xs) :
    e.left + (e.item.elim 0 fun x => d x + 1) = e.right := by
  induction xs generalizing s with
  | nil => simp [layout] at h
  | cons x xs ih =>
    rcases List.mem_append.mp h with h|h
    · rcases List.mem_cons.mp h with h|h
      · subst e
        simp [Nat.add_assoc]
      · obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
        simp
    · exact ih _ h

#print axioms layout_left
#print axioms layout_right
#print axioms layout_items
#print axioms layout_exact
end Bin91

