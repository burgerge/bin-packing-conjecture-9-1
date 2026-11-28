import TripleStatement
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Bin91
open Finset
open scoped BigOperators Classical
noncomputable section

/-- 将某个类型的单位质量均分到该类型的所有物理副本。 -/
def kernel {A X : Type*} [Fintype A] [DecidableEq X] (f : A → X) (x : X) (a : A) : ℝ :=
  if f a = x then 1 / ((univ.filter fun i => f i = x).card : ℝ) else 0

theorem kernel_nonneg {A X : Type*} [Fintype A] [DecidableEq X] (f : A → X) (x : X) (a : A) :
    0 ≤ kernel f x a := by unfold kernel; split_ifs <;> positivity

theorem kernel_total {A X : Type*} [Fintype A] [DecidableEq X] (f : A → X) {x : X} (h : ∃ a, f a = x) :
    ∑ a, kernel f x a = 1 := by
  classical
  have pos : 0 < (univ.filter fun a => f a = x).card := by
    obtain ⟨a,ha⟩ := h
    exact card_pos.mpr ⟨a,by simp [ha]⟩
  simp [kernel, ← sum_filter, pos.ne']

theorem kernel_marg {A X E : Type*} [Fintype A] [Fintype E]
    [DecidableEq X]
    (f : A → X) (g : E → X) (w : E → ℝ)
    (marg : ∀ x, (∑ e, if g e = x then w e else 0) = ((univ.filter fun a => f a = x).card : ℝ))
    (a : A) : ∑ e, w e * kernel f (g e) a = 1 := by
  classical
  have pos : 0 < (univ.filter fun i => f i = f a).card := card_pos.mpr ⟨a,by simp⟩
  calc
    _ = (∑ e, if g e = f a then w e else 0) / ((univ.filter fun i => f i = f a).card : ℝ) := by
      rw [Finset.sum_div]
      apply sum_congr rfl
      intro e _
      by_cases eq : g e = f a <;> simp [kernel,eq,Ne.symm,eq_comm,div_eq_mul_inv]
    _ = 1 := by rw [marg]; exact div_self (by exact_mod_cast pos.ne')

/-- 三个角色分别有整数库存时，将按类型给出的恰满分数表提升到带标号的原题。 -/
theorem lift_three {R A U X Y Z E : Type*}
    [Fintype R] [Fintype A] [Fintype U] [Fintype E]
    [DecidableEq R] [DecidableEq A] [DecidableEq U]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (r : R → X) (a : A → Y) (u : U → Z)
    (re : E → X) (ae : E → Y) (ue : E → Z) (w : E → ℝ) (pos : ∀ e, 0 ≤ w e)
    (mr : ∀ x, (∑ e, if re e = x then w e else 0) = ((univ.filter fun i => r i = x).card : ℝ))
    (ma : ∀ y, (∑ e, if ae e = y then w e else 0) = ((univ.filter fun i => a i = y).card : ℝ))
    (mu : ∀ z, (∑ e, if ue e = z then w e else 0) = ((univ.filter fun i => u i = z).card : ℝ))
    (er : ∀ e, w e ≠ 0 → ∃ i, r i = re e)
    (ea : ∀ e, w e ≠ 0 → ∃ i, a i = ae e)
    (eu : ∀ e, w e ≠ 0 → ∃ i, u i = ue e)
    (p : X → ℝ) (q : Y → ℝ) (t : Z → ℝ)
    (zero : ∀ e, w e ≠ 0 → p (re e) + q (ae e) + t (ue e) = 0) :
    ZeroFractional (Sum.elim (p ∘ r) (Sum.elim (q ∘ a) (t ∘ u))) := by
  classical
  let edge (j : E × R × A × U) : Finset (R ⊕ A ⊕ U) :=
    {Sum.inl j.2.1, Sum.inr (Sum.inl j.2.2.1), Sum.inr (Sum.inr j.2.2.2)}
  let wt (j : E × R × A × U) := w j.1 * kernel r (re j.1) j.2.1 *
    kernel a (ae j.1) j.2.2.1 * kernel u (ue j.1) j.2.2.2
  apply fractional_of_columns _ edge wt
  · intro j
    exact mul_nonneg (mul_nonneg (mul_nonneg (pos _) (kernel_nonneg ..)) (kernel_nonneg ..)) (kernel_nonneg ..)
  · rintro ⟨e,i,j,k⟩ h
    change w e * kernel r (re e) i * kernel a (ae e) j * kernel u (ue e) k ≠ 0 at h
    have he : w e ≠ 0 := by intro hh; simp [hh] at h
    have hr : r i = re e := by by_contra hh; simp [kernel,hh] at h
    have ha : a j = ae e := by by_contra hh; simp [kernel,hh] at h
    have hu : u k = ue e := by by_contra hh; simp [kernel,hh] at h
    simpa [edge,Function.comp_def, hr,ha,hu,add_assoc] using (show True ∧ p (re e) + q (ae e) + t (ue e) = 0 from ⟨trivial,zero e he⟩)
  · intro v
    simp only [Fintype.sum_prod_type]
    rcases v with i|j
    · convert kernel_marg r re w mr i using 1
      apply sum_congr rfl
      intro e _
      by_cases he : w e = 0
      · simp [wt,he]
      · simp [edge,wt, ← Finset.mul_sum, kernel_total _ (ea e he), kernel_total _ (eu e he)]
    · rcases j with j|k
      · convert kernel_marg a ae w ma j using 1
        apply sum_congr rfl
        intro e _
        by_cases he : w e = 0
        · simp [wt,he]
        · simp [edge,wt, ← Finset.mul_sum, ← Finset.sum_mul, kernel_total _ (er e he), kernel_total _ (eu e he)]
      · convert kernel_marg u ue w mu k using 1
        apply sum_congr rfl
        intro e _
        by_cases he : w e = 0
        · simp [wt,he]
        · simp [edge,wt, ← Finset.mul_sum, ← Finset.sum_mul, kernel_total _ (er e he), kernel_total _ (ea e he)]

#print axioms lift_three
end
end Bin91

