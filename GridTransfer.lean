import GridFractional
import GridDecode
import TripleRelabel

namespace Bin91
open Finset
open scoped BigOperators Classical
noncomputable section
variable {I H : Type} [Fintype I] [DecidableEq I] [Fintype H]

/-- 从所有长度标号的装法恢复原始带标号物品的装法。 -/
theorem Source.restrict (S : Source I H) (B : ℕ) (h : Boxing S.len S.C B) :
    Boxing (fun i => S.d i+1) S.C B := by
  obtain ⟨f,hf⟩ := h
  refine ⟨fun i => f (.inl i),fun j => ?_⟩
  have hh := hf j
  rw [Fintype.sum_sum_type] at hh
  exact (Nat.le_add_right _ _).trans hh

/-- 从任意足够难的源实例，构造题面全部假设下的匹配缺额。 -/
theorem Source.transfer (S : Source I H) (k : ℕ)
    (hard : ∀ B, Boxing (fun i => S.d i+1) S.C B → S.b+8*k < B) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : Fin (3*m) → ℝ, (∑ v, a v) = 0 ∧ ZeroFractional a ∧
      ∀ F, NonposMatching a F → F.card+k < m := by
  classical
  let M := S.b*S.C
  let V := Vertex S.b S.C S.Token
  have card : Fintype.card V = 3*M := by
    simp only [V,Vertex,Slot,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,S.token_card,M]
    omega
  have total : (∑ v : V, charge (tag v)) = 9*M := by
    simp [V,Vertex,Slot,Fintype.sum_sum_type,tag,charge,S.token_card,M]; ring
  refine ⟨M,Nat.mul_pos S.bp S.cp,standard_counterexample M k card (value S.len) S.perfect ?_⟩
  intro F hF
  have massF := matching_loss M tag F card total hF.2 (fun e he =>
    ⟨(hF.1 e he).1,primary_of_legal S.len e (hF.1 e he).1 (hF.1 e he).2⟩)
  obtain ⟨P,fit⟩ := extract S.len F hF
  have pk := decode S.bp S.token_card P S.len S.len_bound fit
  have hh := hard _ (S.restrict _ pk)
  simp only [Fintype.card_coe] at hh
  change S.b + 8*k < S.b + 2*(M-(F.filter (HasRoles tag)).card) at hh
  omega

#print axioms Source.transfer
end
end Bin91

