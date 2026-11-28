import GridSource
import GridSlots
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

namespace Bin91
open Finset
open scoped BigOperators
noncomputable section
variable {I H : Type} [Fintype I] [DecidableEq I] [Fintype H]
namespace Source
variable (S : Source I H)

theorem token_marg (z : Option (Option I)) :
    (∑ e : S.Atom, if (S.arc e).item = z then S.wt e else 0) =
      ((univ.filter fun i : S.Token => S.key i = z).card : ℝ) := by
  rcases z with _|(_|i)
  · rw [S.idle_mass,Finset.card_filter]
    simp only [Token,Fintype.sum_sum_type]
    simp [key]
  · rw [S.unit_mass,Finset.card_filter]
    simp only [Token,Fintype.sum_sum_type]
    simp [key]
  · rw [S.orig_mass,Finset.card_filter]
    simp only [Token,Fintype.sum_sum_type]
    simp [key]

private theorem marginal_support {A X E : Type*} [Fintype A] [Fintype E] [DecidableEq X]
    (f : A → X) (g : E → X) (w : E → ℝ) (pos : ∀ e, 0 ≤ w e)
    (m : ∀ x, (∑ e, if g e = x then w e else 0) = ((univ.filter fun a => f a = x).card : ℝ))
    (e : E) (he : w e ≠ 0) : ∃ i, f i = g e := by
  classical
  have hh := single_le_sum (s := (univ : Finset E)) (f := fun j => if g j = g e then w j else 0)
    (fun i _ => by split_ifs <;> simp [pos]) (mem_univ e)
  rw [ite_eq_left rfl,m] at hh
  have hc : 0 < (univ.filter fun a => f a = g e).card := by exact_mod_cast ((lt_of_le_of_ne (pos e) (Ne.symm he)).trans_le hh)
  obtain ⟨a,ha⟩ := card_pos.mp hc
  exact ⟨a,(mem_filter.mp ha).2⟩

def lengthKey (z : Option (Option I)) : ℕ := z.elim 0 fun t => extra S.d t+1

theorem perfect : ZeroFractional (value (b := S.b) (C := S.C) S.len) := by
  let r (i : Slot S.b S.C) := i.2.val
  let a (i : Slot S.b S.C) := i.2.val+1
  let re (e : S.Atom) := (S.arc e).left
  let ae (e : S.Atom) := (S.arc e).right
  let ue (e : S.Atom) := (S.arc e).item
  let T := 4*(S.C : ℝ)+1
  let p (x : ℕ) := -3*T+(x : ℝ)
  let q (x : ℕ) := 2*T-(x : ℝ)
  let t (z : Option (Option I)) := T+(S.lengthKey z : ℝ)
  have mr (x : ℕ) : (∑ e, if re e = x then S.wt e else 0) =
      ((univ.filter fun i => r i = x).card : ℝ) := by
    rw [show (univ.filter fun i => r i = x).card = _ from slot_count S.b S.C x, S.row_mass]
    split_ifs <;> simp
  have ma (x : ℕ) : (∑ e, if ae e = x then S.wt e else 0) =
      ((univ.filter fun i => a i = x).card : ℝ) := by
    rw [show (univ.filter fun i => a i = x).card = _ from slot_end_count S.b S.C x, S.end_mass]
    split_ifs <;> simp
  have pos (e : S.Atom) : 0 ≤ S.wt e := S.nonneg _
  have hu := S.token_marg
  have zero (e : S.Atom) (_ : S.wt e ≠ 0) : p (re e) + q (ae e) + t (ue e) = 0 := by
    have hh := layout_exact (extra S.d) 0 (blocks S.d S.C (S.conf e.1)) (S.arc e) (List.getElem_mem _)
    change (S.arc e).left + S.lengthKey (S.arc e).item = (S.arc e).right at hh
    have hh' : ((S.arc e).left : ℝ) + S.lengthKey (S.arc e).item = (S.arc e).right := by exact_mod_cast hh
    dsimp [p,q,t,re,ae,ue]
    linarith
  have hh := lift_three r a S.key re ae ue S.wt pos mr ma hu
    (marginal_support r re S.wt pos mr) (marginal_support a ae S.wt pos ma)
    (marginal_support S.key ue S.wt pos hu) p q t zero
  convert hh using 1
  funext v
  rcases v with v|(v|(i|(_|_))) <;>
    simp [value,tag,primary,disp,Source.len,Source.key,Source.lengthKey,extra,p,q,t,T,r,a,Function.comp_def] <;> ring

#print axioms perfect
end Source
end
end Bin91

