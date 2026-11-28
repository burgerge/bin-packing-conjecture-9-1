import OAI.Computability.BinPacking.Configurations.ConfigurationLP

namespace Bin91
open Finset OAI.BinPackingGap
open scoped BigOperators
noncomputable section

/-- 有限个正有理尺寸可同时通分成正整数。 -/
theorem integer_units {T : Type*} [Fintype T] (s : T → ℚ) (hp : ∀ i, 0 < s i) :
    ∃ C : ℕ, 0 < C ∧ ∃ d : T → ℕ, ∀ i, (s i)*(C : ℚ) = (d i + 1 : ℕ) := by
  classical
  let C := ∏ i, (s i).den
  have pc : 0 < C := Finset.prod_pos (fun i _ => (s i).den_pos)
  have one (i : T) : ∃ d : ℕ, (s i)*(C : ℚ) = (d+1 : ℕ) := by
    have hd : (s i).den ∣ C := Finset.dvd_prod_of_mem _ (mem_univ i)
    obtain ⟨k,hk⟩ := hd
    have h₁ := (s i).num_div_den
    have h₂ : ((s i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (s i).den_pos.ne'
    have h₃ := (div_eq_iff h₂).mp h₁
    have hn : 0 < (s i).num := by
      have : (0:ℚ) < (s i).num := h₃ ▸ mul_pos (hp i) (by exact_mod_cast (s i).den_pos)
      exact_mod_cast this
    have hnat : (((s i).num.toNat : ℕ) : ℚ) = (s i).num := by
      exact_mod_cast Int.toNat_of_nonneg hn.le
    have pos : 0 < (s i).num.toNat*k := by
      have pk : 0 < k := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hk; omega
      exact Nat.mul_pos (by omega) pk
    refine ⟨(s i).num.toNat*k-1,?_⟩
    rw [Nat.sub_add_cancel pos,hk]
    push_cast
    rw [hnat,← mul_assoc,← h₃]
  choose d hd using one
  exact ⟨C,pc,d,hd⟩

/-- 5B 件物品、每箱最多五件与 LP=B 迫使最优分数装法的每个副本恰好覆盖一次。 -/
theorem tight_coverage (I : Instance) (B : ℕ) (count : I.n = 5*B)
    (large : ∀ i, (1/6 : ℚ) < I.size i) (lp : individualLP I = B) :
    ∃ w : IndividualConfiguration I → ℝ, (∀ h, 0 ≤ w h) ∧
      (∑ h, w h) = (B : ℝ) ∧ ∀ i : I.Item, (∑ h, if i ∈ h.val then w h else 0) = 1 := by
  classical
  obtain ⟨w,hw,ho⟩ := individualLP_attained I
  have tot : (∑ h, w h) = (B : ℝ) := ho.trans lp
  let cov (i : I.Item) := ∑ h, individualMatrix I h i * w h
  have low (i) : 1 ≤ cov i := hw.2 i
  have maxsum : ∑ i, cov i ≤ 5*(B : ℝ) := by
    dsimp [cov]
    rw [sum_comm]
    calc
      _ = ∑ h, (h.val.card : ℝ)*w h := by
        apply sum_congr rfl
        intro h _
        rw [← Finset.sum_mul, individualMatrix_sum]
      _ ≤ ∑ h, 5*w h := sum_le_sum fun h _ => mul_le_mul_of_nonneg_right
        (by exact_mod_cast h.card_le_five large) (hw.1 h)
      _ = _ := by rw [← Finset.mul_sum,tot]
  refine ⟨w,hw.1,tot,fun i => ?_⟩
  have eq : cov i = 1 := by
    by_contra hn
    have strict := Finset.sum_lt_sum (s := (univ : Finset I.Item)) (fun j _ => low j)
      ⟨i,mem_univ _,lt_of_le_of_ne (low i) (Ne.symm hn)⟩
    simp [Instance.Item,count] at strict
    linarith
  simpa [cov, individualMatrix, ite_mul] using eq

#print axioms tight_coverage
#print axioms integer_units
end
end Bin91

