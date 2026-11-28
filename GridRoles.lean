import TripleCount
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Positivity

namespace Bin91
open Finset
open scoped BigOperators Classical
noncomputable section
abbrev Slot (b C : ℕ) := Fin b × Fin C
abbrev Vertex (b C : ℕ) (U : Type*) := Slot b C ⊕ Slot b C ⊕ U
variable {b C : ℕ} {U : Type*} [DecidableEq U]

def tag : Vertex b C U → Role := Sum.elim (fun _ => .row) (Sum.elim (fun _ => .col) (fun _ => .tok))
def disp (d : U → ℕ) : Vertex b C U → ℤ :=
  Sum.elim (fun r => r.2.val) (Sum.elim (fun a => -(a.2.val+1 : ℤ)) (fun u => d u))
def value (d : U → ℕ) (v : Vertex b C U) : ℝ :=
  (((4*(C : ℤ)+1)*primary (tag v) + disp d v : ℤ) : ℝ)

omit [DecidableEq U] in
theorem primary_of_legal (d : U → ℕ) (e : Finset (Vertex b C U)) (card : e.card = 3)
    (nonpos : ∑ v ∈ e, value d v ≤ 0) : ∑ v ∈ e, primary (tag v) ≤ 0 := by
  have lo (v : Vertex b C U) : -(C : ℤ) ≤ disp d v := by
    rcases v with r|a
    · simp [disp]
    · rcases a with a|u
      · have := a.2.isLt
        simp [disp]; omega
      · simp [disp]
  have bound := Finset.sum_le_sum (s := e) (fun v _ => lo v)
  simp only [Finset.sum_const,card,nsmul_eq_mul] at bound
  have q : (∑ v ∈ e, ((4*(C : ℤ)+1)*primary (tag v) + disp d v)) ≤ 0 := by
    unfold value at nonpos
    exact_mod_cast nonpos
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at q
  by_contra! hp
  have one : (1 : ℤ) ≤ ∑ v ∈ e, primary (tag v) := hp
  have := mul_le_mul_of_nonneg_left one (show (0:ℤ) ≤ 4*C+1 by positivity)
  norm_num at bound this
  omega

theorem actual {e : Finset (Vertex b C U)} (good : HasRoles tag e) (card : e.card = 3) :
    ∃ r a u, e = {Sum.inl r, Sum.inr (Sum.inl a), Sum.inr (Sum.inr u)} := by
  obtain ⟨vr,hr,hr'⟩ := good .row
  obtain ⟨va,ha,ha'⟩ := good .col
  obtain ⟨vu,hu,hu'⟩ := good .tok
  rcases vr with r|(a|u) <;> simp [tag] at hr'
  rcases va with v|(a|v) <;> simp [tag] at ha'
  rcases vu with v|(v|u) <;> simp [tag] at hu'
  refine ⟨r,a,u,Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
  · intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl <;> assumption
  · simp [card]

structure GoodData (b C : ℕ) (U G : Type*) where
  row : G ↪ Slot b C
  col : G ↪ Slot b C
  tok : G ↪ U

theorem extract (d : U → ℕ) (F : Finset (Finset (Vertex b C U))) (matchF : NonposMatching (value d) F) :
    ∃ P : GoodData b C U ↥(F.filter (HasRoles tag)),
      ∀ g, (P.row g).2.val + d (P.tok g) ≤ (P.col g).2.val+1 := by
  let G := ↥(F.filter (HasRoles tag))
  have h (g : G) := actual (Finset.mem_filter.mp g.property).2
    (matchF.1 _ (Finset.mem_filter.mp g.property).1).1
  choose r a u he using h
  have memF (i : G) := (Finset.mem_filter.mp i.property).1
  have same (i j : G) (v : Vertex b C U) (hi : v ∈ i.val) (hj : v ∈ j.val) : i = j := by
    apply Subtype.ext
    by_contra ne
    exact (Finset.disjoint_left.mp (matchF.2 (memF i) (memF j) ne)) hi hj
  refine ⟨⟨⟨r, ?_⟩,⟨a,?_⟩,⟨u,?_⟩⟩,?_⟩
  · intro i j eq
    apply same i j (.inl (r i)) <;> simp [he,eq]
  · intro i j eq
    apply same i j (.inr (.inl (a i))) <;> simp [he,eq]
  · intro i j eq
    apply same i j (.inr (.inr (u i))) <;> simp [he,eq]
  · intro g
    have hle := (matchF.1 _ (memF g)).2
    rw [he g] at hle
    simp [value,tag,primary,disp] at hle
    dsimp
    exact_mod_cast (show ((r g).2.val : ℝ) + d (u g) ≤ (a g).2.val + 1 by linarith)

#print axioms primary_of_legal
#print axioms extract
end
end Bin91

