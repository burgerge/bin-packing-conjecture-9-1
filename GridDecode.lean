import GridDepth
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Sum

namespace Bin91
open Finset
open scoped BigOperators Classical
noncomputable section

def Boxing {U : Type*} [Fintype U] (d : U → ℕ) (C B : ℕ) : Prop :=
  ∃ f : U → Fin B, ∀ j, (∑ u, if f u = j then d u else 0) ≤ C

theorem pack_good {U G : Type} [Fintype G] [DecidableEq G]
    {b C : ℕ} (bp : 0 < b) (P : GoodData b C U G) (d : U → ℕ)
    (fit : ∀ g, (P.row g).2.val+d (P.tok g) ≤ (P.col g).2.val+1) :
    Boxing (fun g => d (P.tok g)) C (b+(b*C-Fintype.card G)) := by
  let l (i : G) := (P.row i).2.val
  let v (i : G) := d (P.tok i)
  let K := b+(b*C-Fintype.card G)
  let s := univ.filter fun i => 0 < v i
  have depth (t : ℕ) : (s.filter fun i => l i ≤ t ∧ t < l i+v i).card ≤ K := by
    have h := nat_slice_bound P.row P.col (fun i => i.2.val) (fun i => i.2.val+1) v t fit
    have hh := slot_prefix b C t
    simp only [Slot,Fintype.card_prod,Fintype.card_fin] at h
    have inc := card_le_card (filter_subset_filter (fun i => l i ≤ t ∧ t < l i+v i) (subset_univ s))
    apply inc.trans
    let n := (univ.filter (fun i : Slot b C => i.2.val+1 ≤ t)).card
    apply Nat.le_of_add_le_add_right (b := n)
    calc
      _ ≤ _ := h
      _ ≤ (n+b)+(b*C-Fintype.card G) := Nat.add_le_add_right hh _
      _ = K+n := by dsimp only [K]; omega
  obtain ⟨f,bound,sep⟩ := color_intervals l (fun i => l i+v i) K s
    (fun i hi => Nat.lt_add_of_pos_right (mem_filter.mp hi).2) depth
  let col (i : G) : Fin K := if h : i ∈ s then ⟨f i,bound i h⟩ else ⟨0,by dsimp [K]; omega⟩
  refine ⟨col,fun j => ?_⟩
  let A := s.filter fun i => f i = j.val
  have hcap := color_capacity l v C A (fun i _ => (fit i).trans (P.col i).2.isLt)
    (fun i hi k hk ne => sep i (mem_filter.mp hi).1 k (mem_filter.mp hk).1 ne
      ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm))
  calc
    _ = ∑ i ∈ A, v i := by
      dsimp [A,s]
      simp only [Finset.sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases hp : i ∈ s
      · have p := (mem_filter.mp hp).2
        simp [col,hp,Fin.ext_iff,v,p]
      · have p : v i = 0 := by simpa [s] using hp
        change (if col i = j then v i else 0) = _
        simp [p]
    _ ≤ C := hcap

/-- 未匹配的长度标号每件单独使用一个箱。把两类箱号统一成 Fin。 -/
theorem add_missing {U G : Type*} [Fintype U] [Fintype G]
    (p : G ↪ U) (d : U → ℕ) (C K : ℕ) (bound : ∀ u, d u ≤ C)
    (hg : Boxing (fun g => d (p g)) C K) : Boxing d C (K+(Fintype.card U-Fintype.card G)) := by
  classical
  obtain ⟨f,hf⟩ := hg
  let T := {u : U // u ∉ Set.range p}
  let E : G ⊕ T ≃ U := ((Equiv.ofInjective p p.injective).sumCongr (Equiv.refl T)).trans
    (Equiv.sumCompl (· ∈ Set.range p))
  have cardT : Fintype.card T = Fintype.card U-Fintype.card G := by
    have h := Fintype.card_congr E
    rw [Fintype.card_sum] at h
    omega
  let J : Fin K ⊕ T ≃ Fin (K+(Fintype.card U-Fintype.card G)) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_sum,Fintype.card_fin,cardT])
  let c : G ⊕ T → Fin K ⊕ T := Sum.map f id
  refine ⟨fun u => J (c (E.symm u)), fun j => ?_⟩
  obtain ⟨k,rfl⟩ := J.surjective j
  rw [← E.sum_comp (fun u => if J (c (E.symm u)) = J k then d u else 0)]
  simp only [Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq,Fintype.sum_sum_type]
  rcases k with j|t
  · have el (g : G) : E (.inl g) = p g := rfl
    simpa [c,el] using hf j
  · have er (s : T) : E (.inr s) = s.val := rfl
    simp [c,er]
    rw [Finset.sum_eq_single t]
    · simpa using bound t.val
    · intro i _ ne; simp [ne]
    · simp

theorem decode {U G : Type} [Fintype U] [Fintype G] [DecidableEq G]
    {b C : ℕ} (bp : 0 < b) (card : Fintype.card U = b*C)
    (P : GoodData b C U G) (d : U → ℕ) (bound : ∀ u, d u ≤ C)
    (fit : ∀ g, (P.row g).2.val+d (P.tok g) ≤ (P.col g).2.val+1) :
    Boxing d C (b+2*(b*C-Fintype.card G)) := by
  have h := add_missing P.tok d C _ bound (pack_good bp P d fit)
  rw [card] at h
  convert h using 1; omega

#print axioms decode
end
end Bin91

