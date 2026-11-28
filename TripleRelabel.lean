import TripleStatement
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.EquivFin

namespace Bin91
open Finset
open scoped BigOperators Classical
noncomputable section

theorem relabel_fractional {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (a : V → ℝ) (frac : ZeroFractional a) : ZeroFractional (a ∘ e.symm) := by
  classical
  obtain ⟨w,hp,hv,hm⟩ := frac
  apply fractional_of_columns _ (fun s => s.map e.toEmbedding) w hp
  · intro s hs
    have h := hv s hs
    simpa [Function.comp_def] using h
  · intro v
    obtain ⟨v,rfl⟩ := e.surjective v
    simpa using hm v

theorem relabel_matching {V W : Type*} [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (a : W → ℝ) (F : Finset (Finset V)) (h : NonposMatching (a ∘ e) F) :
    NonposMatching a (F.map e.finsetCongr.toEmbedding) := by
  classical
  constructor
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    simpa [Equiv.finsetCongr, Function.comp_def] using h.1 x hx
  · intro y hy z hz ne
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hz
    have xw : x ≠ w := by rintro rfl; exact ne rfl
    change Disjoint (x.map e.toEmbedding) (w.map e.toEmbedding)
    exact (Finset.disjoint_map e.toEmbedding).mpr (h.2 hx hw xw)

/-- 任意有限标号实现都可以严格搬运为题面中的 Fin (3m)。 -/
theorem standard_counterexample {V : Type} [Fintype V] [DecidableEq V]
    (m k : ℕ) (num : Fintype.card V = 3*m) (a : V → ℝ)
    (frac : ZeroFractional a) (bad : ∀ F, NonposMatching a F → F.card+k < m) :
    ∃ a' : Fin (3*m) → ℝ, (∑ v, a' v) = 0 ∧ ZeroFractional a' ∧
      ∀ F, NonposMatching a' F → F.card+k < m := by
  let e := Fintype.equivFinOfCardEq num
  have hf := relabel_fractional e a frac
  refine ⟨_,fractional_total hf,hf,?_⟩
  intro F hF
  have h := relabel_matching e.symm a F hF
  simpa using bad _ h

#print axioms standard_counterexample
end
end Bin91

