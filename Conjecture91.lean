import GridTransfer
import UpstreamData
import OAI.Computability.BinPacking.Results.StructuralGap

namespace Bin91
open Finset OAI.BinPackingGap
open scoped BigOperators
noncomputable section

/-- 对每个自然数 k，原猜想的全部假设可以与大于 k 的匹配缺额同时成立。 -/
theorem unbounded_deficit (k : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : Fin (3*m) → ℝ, (∑ v, a v) = 0 ∧ ZeroFractional a ∧
      ∀ F, NonposMatching a F → F.card+k < m := by
  classical
  obtain ⟨I,B,hn,large,gap,lp,_⟩ := structural_additive_gap (8*k)
  have bp : 0 < B := by have hh := opt_le_n I; omega
  obtain ⟨w,pos,tot,cov⟩ := tight_coverage I B hn (fun i => (large i).1) lp
  obtain ⟨C,cp,d,scale⟩ := integer_units I.size I.size_pos
  have sm (s : Finset I.Item) : (mass d s : ℚ) = (∑ i ∈ s, I.size i)*C := by
    simp only [mass,Nat.cast_sum,Finset.sum_mul,scale]
  have cap (h : IndividualConfiguration I) : mass d h.val ≤ C := by
    have hh : (mass d h.val : ℚ) ≤ C := by
      rw [sm]
      simpa using mul_le_mul_of_nonneg_right h.property (show (0:ℚ) ≤ C by positivity)
    exact_mod_cast hh
  have size (i : I.Item) : d i+1 ≤ C := by
    have hh := mul_le_mul_of_nonneg_right (I.size_le_one i) (show (0:ℚ) ≤ C by positivity)
    rw [scale,one_mul] at hh
    exact_mod_cast hh
  let S : Source I.Item (IndividualConfiguration I) :=
    ⟨B,C,bp,cp,d,Subtype.val,w,pos,tot,cov,cap,size⟩
  apply S.transfer k
  intro N pk
  obtain ⟨f,hf⟩ := pk
  have actual : HasPacking I N := by
    refine ⟨⟨f,fun j => ?_⟩⟩
    have h := hf j
    change (∑ i, if f i = j then d i+1 else 0) ≤ C at h
    have scaled : (∑ i, if f i = j then I.size i else 0)*(C : ℚ) =
        ((∑ i, if f i = j then d i+1 else 0 : ℕ) : ℚ) := by
      simp only [Finset.sum_mul,Nat.cast_sum]
      apply sum_congr rfl
      intro i _
      split_ifs <;> simp [scale]
    have bound : (∑ i, if f i = j then I.size i else 0)*(C : ℚ) ≤ 1*C := by
      rw [scaled,one_mul]
      exact_mod_cast h
    exact le_of_mul_le_mul_right bound (by exact_mod_cast cp)
  exact gap.trans_le (opt_le_of_hasPacking actual)

/-- Yuan、Teng、Sun 第 9.1 号猜想的反证。 -/
theorem conjecture91_false : ¬ Conjecture91 := by
  intro claimed
  obtain ⟨m,hm,a,hz,hf,bad⟩ := unbounded_deficit 2
  obtain ⟨F,hF,large⟩ := claimed m hm a hz hf
  exact (Nat.not_lt_of_ge large) (bad F hF)

#print axioms unbounded_deficit
#print axioms conjecture91_false
end
end Bin91

