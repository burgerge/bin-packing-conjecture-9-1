import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

namespace Bin91
open Finset
open scoped BigOperators

/-- 用不超过最大截面深度的颜色给半开整数区间染色。 -/
theorem color_intervals {ι : Type*} [DecidableEq ι] (l r : ι → ℕ)
    (K : ℕ) (s : Finset ι) (pos : ∀ i ∈ s, l i < r i)
    (depth : ∀ t, (s.filter fun i => l i ≤ t ∧ t < r i).card ≤ K) :
    ∃ f : ι → ℕ, (∀ i ∈ s, f i < K) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i = f j → r i ≤ l j ∨ r j ≤ l i := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : s.Nonempty
    · obtain ⟨v, hv, hm⟩ := s.exists_max_image l he
      let u := s.erase v
      have hu : u ⊂ s := erase_ssubset hv
      have hd (t : ℕ) : (u.filter fun i => l i ≤ t ∧ t < r i).card ≤ K :=
        (card_le_card (filter_subset_filter _ hu.le)).trans (depth t)
      obtain ⟨f, hK, hf⟩ := ih u hu (fun i hi => pos i (hu.le hi)) hd
      let busy := u.filter fun i => l v < r i
      let used := busy.image f
      have incl : insert v busy ⊆ s.filter (fun i => l i ≤ l v ∧ l v < r i) := by
        intro i hi
        rcases mem_insert.mp hi with h|h
        · subst i
          exact mem_filter.mpr ⟨hv, le_rfl, pos v hv⟩
        · obtain ⟨h₁,h₂⟩ := mem_filter.mp h
          exact mem_filter.mpr ⟨hu.le h₁, hm i (hu.le h₁), h₂⟩
      have vn : v ∉ busy := by simp [busy,u]
      have h₁ := (card_le_card incl).trans (depth (l v))
      rw [card_insert_of_notMem vn] at h₁
      have h₂ : used.card ≤ busy.card := card_image_le
      obtain ⟨c,hc,hc'⟩ : ∃ c ∈ range K, c ∉ used := by
        by_contra! h
        have hs : range K ⊆ used := h
        have := card_le_card hs
        simp only [card_range] at this
        omega
      refine ⟨fun i => if i = v then c else f i, ?_, ?_⟩
      · intro i hi
        dsimp only
        split_ifs with e
        · exact mem_range.mp hc
        · exact hK i (mem_erase.mpr ⟨e,hi⟩)
      · have aft (i : ι) (hi : i ∈ s) (ne : i ≠ v) (eq : f i = c) : r i ≤ l v := by
          by_contra! hh
          exact hc' (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hi⟩,hh⟩,eq⟩)
        intro i hi j hj ne eq
        by_cases e : i = v
        · subst i
          have h := aft j hj (Ne.symm ne) (by simpa [Ne.symm ne] using eq.symm)
          exact Or.inr h
        · by_cases e' : j = v
          · subst j
            exact Or.inl (aft i hi e (by simpa [e] using eq))
          · exact hf i (mem_erase.mpr ⟨e,hi⟩) j (mem_erase.mpr ⟨e',hj⟩) ne
              (by simpa [e,e'] using eq)
    · have he' := Finset.not_nonempty_iff_eq_empty.mp he
      subst s
      exact ⟨fun _ => 0, by simp, by simp⟩

/-- 同色的互不重叠区间能装进一个容量为 C 的箱。 -/
theorem color_capacity {ι : Type*} [DecidableEq ι] (l d : ι → ℕ)
    (C : ℕ) (s : Finset ι) (ends : ∀ i ∈ s, l i + d i ≤ C)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → l i + d i ≤ l j ∨ l j + d j ≤ l i) :
    ∑ i ∈ s, d i ≤ C := by
  classical
  let A (i : ι) := Finset.Ico (l i) (l i + d i)
  have dis : (s : Set ι).PairwiseDisjoint A := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro t ht h't
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp ht
    obtain ⟨h₃,h₄⟩ := Finset.mem_Ico.mp h't
    rcases sep i hi j hj ne with h|h <;> omega
  have sub : s.biUnion A ⊆ range C := by
    intro t ht
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp ht
    exact mem_range.mpr ((mem_Ico.mp h).2.trans_le (ends i hi))
  have h := card_le_card sub
  rw [card_biUnion dis, card_range] at h
  simpa [A, Nat.card_Ico] using h

#print axioms color_intervals
#print axioms color_capacity
end Bin91

