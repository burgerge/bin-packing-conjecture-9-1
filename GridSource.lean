import GridColumn
import GridRoles
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Bin91
open Finset
open scoped BigOperators
noncomputable section
variable {I H : Type*} [Fintype I] [DecidableEq I] [Fintype H]

/-- 整数容量的源实例与按原始副本恰覆盖一次的实数配置权重。 -/
structure Source (I H : Type*) [Fintype I] [DecidableEq I] [Fintype H] where
  b : ℕ
  C : ℕ
  bp : 0 < b
  cp : 0 < C
  d : I → ℕ
  conf : H → Finset I
  w : H → ℝ
  nonneg : ∀ h, 0 ≤ w h
  total : ∑ h, w h = (b : ℝ)
  cover : ∀ i, (∑ h, if i ∈ conf h then w h else 0) = 1
  cap : ∀ h, mass d (conf h) ≤ C
  size_le : ∀ i, d i+1 ≤ C

namespace Source
variable (S : Source I H)
def units := S.b*S.C - ∑ i, (S.d i+1)
def idles := ∑ i, S.d i
abbrev Token := I ⊕ Fin S.units ⊕ Fin S.idles
def key : S.Token → Option (Option I) :=
  Sum.elim (fun i => some (some i)) (Sum.elim (fun _ => some none) (fun _ => none))
def len : S.Token → ℕ := Sum.elim (fun i => S.d i+1) (Sum.elim (fun _ => 1) (fun _ => 0))
theorem len_bound (u : S.Token) : S.len u ≤ S.C := by
  rcases u with i|(u|u)
  · exact S.size_le i
  · exact S.cp
  · exact Nat.zero_le _

theorem weighted (f : I → ℝ) :
    ∑ h, (∑ i ∈ S.conf h, f i)*S.w h = ∑ i, f i := by
  classical
  calc
    _ = ∑ h, ∑ i, f i*(if i ∈ S.conf h then S.w h else 0) := by
      apply sum_congr rfl
      intro h _
      simp [Finset.sum_mul, mul_ite]
    _ = ∑ i, f i := by
      rw [sum_comm]
      simp only [← Finset.mul_sum,S.cover,mul_one]

theorem volume_bound : ∑ i, (S.d i+1) ≤ S.b*S.C := by
  have hh := sum_le_sum (s := (univ : Finset H)) (fun h _ =>
    mul_le_mul_of_nonneg_right (show (mass S.d (S.conf h) : ℝ) ≤ S.C by exact_mod_cast S.cap h) (S.nonneg h))
  have hw := S.weighted (fun i => ((S.d i+1 : ℕ) : ℝ))
  simp only [mass, Nat.cast_sum, ← Finset.mul_sum, S.total] at hh
  rw [hw,mul_comm] at hh
  exact_mod_cast hh

theorem token_card : Fintype.card S.Token = S.b*S.C := by
  have v := S.volume_bound
  simp [Token,units,idles,sum_add_distrib] at *
  omega

abbrev Atom := (h : H) × Fin (col S.d S.C (S.conf h)).length
def arc (e : S.Atom) := (col S.d S.C (S.conf e.1))[e.2]
def wt (e : S.Atom) := S.w e.1

theorem eval_atom {X : Type*} [BEq X] [LawfulBEq X] [DecidableEq X] (f : Arc (Option I) → X) (x : X) :
    (∑ e : S.Atom, if f (S.arc e) = x then S.wt e else 0) =
      ∑ h, (((col S.d S.C (S.conf h)).map f).count x : ℝ) * S.w h := by
  rw [Fintype.sum_sigma]
  exact sum_congr rfl (fun h _ => count_positions _ f x (S.w h))

theorem row_mass (x : ℕ) :
    (∑ e : S.Atom, if (S.arc e).left = x then S.wt e else 0) =
      if x < S.C then (S.b : ℝ) else 0 := by
  rw [S.eval_atom Arc.left]
  simp only [col_row_count S.d S.C _ (S.cap _)]
  split_ifs <;> simp [S.total]

theorem end_mass (x : ℕ) :
    (∑ e : S.Atom, if (S.arc e).right = x then S.wt e else 0) =
      if 1 ≤ x ∧ x ≤ S.C then (S.b : ℝ) else 0 := by
  rw [S.eval_atom Arc.right]
  simp only [col_end_count S.d S.C _ (S.cap _)]
  split_ifs <;> simp [S.total]

theorem orig_mass (i : I) :
    (∑ e : S.Atom, if (S.arc e).item = some (some i) then S.wt e else 0) = 1 := by
  rw [S.eval_atom Arc.item]
  simpa [col_original,ite_mul] using S.cover i

theorem idle_mass :
    (∑ e : S.Atom, if (S.arc e).item = none then S.wt e else 0) = (S.idles : ℝ) := by
  rw [S.eval_atom Arc.item]
  simpa [col_idle,idles] using (S.weighted (fun i => (S.d i : ℝ)))

theorem unit_mass :
    (∑ e : S.Atom, if (S.arc e).item = some none then S.wt e else 0) = (S.units : ℝ) := by
  rw [S.eval_atom Arc.item]
  have sub (h : H) : ((S.C - mass S.d (S.conf h) : ℕ) : ℝ) = (S.C : ℝ) - mass S.d (S.conf h) := Nat.cast_sub (S.cap h)
  simp only [col_unit, sub, sub_mul]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum,
    S.total, units, Nat.cast_sub S.volume_bound, Nat.cast_mul, mass, Nat.cast_sum]
  rw [S.weighted, mul_comm]

end Source
end
end Bin91

