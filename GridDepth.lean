import GridSlots
import GridColor

namespace Bin91
open Finset
open scoped BigOperators Classical

/-- 按整数格点对半开区间截面计数。 -/
theorem nat_slice_bound {S J : Type} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]
    (row col : J ↪ S) (a r : S → ℕ) (size : J → ℕ) (t : ℕ)
    (fits : ∀ j, a (row j)+size j ≤ r (col j)) :
    (univ.filter (fun j => a (row j) ≤ t ∧ t < a (row j)+size j)).card +
      (univ.filter (fun i => r i ≤ t)).card ≤
    (univ.filter (fun i => a i ≤ t)).card + (Fintype.card S - Fintype.card J) := by
  classical
  let live : Finset J := univ.filter (fun j => a (row j) ≤ t ∧ t < a (row j)+size j)
  let ended : Finset J := univ.filter (fun j => r (col j) ≤ t)
  let starts : Finset S := univ.filter (fun i => a i ≤ t)
  let ends : Finset S := univ.filter (fun i => r i ≤ t)
  have dis : Disjoint live ended := by
    refine Finset.disjoint_left.mpr ?_
    intro j h₁ h₂
    have ht := (mem_filter.mp h₁).2.2
    have he := (mem_filter.mp h₂).2
    have := fits j; omega
  have sub : (live ∪ ended).map row ⊆ starts := by
    intro s hs
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hs
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hj with hj | hj
    · exact (mem_filter.mp hj).2.1
    · have he := (mem_filter.mp hj).2
      have := fits j; omega
  have h₁ := card_le_card sub
  rw [card_map, card_union_of_disjoint dis] at h₁
  let unused := (univ : Finset S) \ (univ : Finset J).map col
  have h₂ : ends ⊆ ended.map col ∪ unused := by
    intro s hs
    by_cases hc : s ∈ (univ : Finset J).map col
    · obtain ⟨j,_,rfl⟩ := mem_map.mp hc
      exact mem_union_left _ (mem_map.mpr ⟨j, mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2⟩,rfl⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,hc⟩)
  have h₃ := le_trans (card_le_card h₂) (card_union_le _ _)
  have hu : unused.card = Fintype.card S - Fintype.card J := by
    dsimp [unused]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_map, card_univ]
  rw [hu, card_map] at h₃
  change live.card + ends.card ≤ starts.card + _
  omega

end Bin91

