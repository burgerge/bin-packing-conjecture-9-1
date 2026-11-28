import TripleStatement
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.DeriveFintype

namespace Bin91
open Finset
open scoped BigOperators
open scoped Classical

inductive Role | row | col | tok deriving DecidableEq

instance : Fintype Role := ⟨{.row,.col,.tok}, by intro x; cases x <;> simp⟩

def primary : Role → ℤ | .row => -3 | .col => 2 | .tok => 1
def charge : Role → ℕ | .row => 2 | .col => 4 | .tok => 3

def HasRoles {V : Type*} (tag : V → Role) (e : Finset V) :=
  ∀ t, ∃ i ∈ e, tag i = t

private theorem role_cases (x y z : Role)
    (h : primary x + primary y + primary z ≤ 0) :
    charge x + charge y + charge z ≤ 9 ∧
      (9 ≤ charge x + charge y + charge z → ∀ t, x = t ∨ y = t ∨ z = t) := by
  revert h
  cases x <;> cases y <;> cases z <;> decide

/-- 局部记账同时涵盖重复角色的合法三元组。 -/
theorem edge_charge {V : Type*} [DecidableEq V] (tag : V → Role) (e : Finset V)
    (hc : e.card = 3) (hp : ∑ i ∈ e, primary (tag i) ≤ 0) :
    (∑ i ∈ e, charge (tag i)) ≤ 8 + (if HasRoles tag e then 1 else 0) := by
  classical
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := Finset.card_eq_three.mp hc
  simp [hxy,hxz,hyz] at hp ⊢
  have h := role_cases (tag x) (tag y) (tag z) (by simpa [add_assoc] using hp)
  split_ifs with hgood
  · omega
  · by_contra! hn
    apply hgood
    intro t
    rcases h.2 (by omega) t with h|h|h
    · exact ⟨x,by simp,h⟩
    · exact ⟨y,by simp,h⟩
    · exact ⟨z,by simp,h⟩

/-- 从任意匹配逐边求和，得到原猜想所允许的全部错配模式的损失界。 -/
theorem matching_loss {V : Type*} [Fintype V] [DecidableEq V]
    (M : ℕ) (tag : V → Role) (F : Finset (Finset V))
    (cV : Fintype.card V = 3*M) (stock : ∑ i, charge (tag i) = 9*M)
    (dis : (F : Set (Finset V)).PairwiseDisjoint id)
    (valid : ∀ e ∈ F, e.card = 3 ∧ ∑ i ∈ e, primary (tag i) ≤ 0) :
    M - (F.filter (HasRoles tag)).card ≤ 4*(M-F.card) := by
  classical
  let used := F.biUnion id
  have cu : used.card = F.card * 3 := by
    change (F.biUnion id).card = _
    rw [card_biUnion dis]
    simpa using sum_congr (s₁ := F) (g := fun _ => 3) rfl (fun e he => (valid e he).1)
  have un : (univ \ used).card = 3*M-F.card*3 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,cu,cV]
  have miss : ∑ v ∈ univ \ used, charge (tag v) ≤ (3*M-F.card*3)*4 := by
    rw [← un]
    exact (sum_le_sum (g := fun _ => 4) (fun i _ => by cases tag i <;> decide)).trans_eq (by simp)
  have take := sum_le_sum (s := F) (fun e he => edge_charge tag e (valid e he).1 (valid e he).2)
  have cgood : (∑ e ∈ F, if HasRoles tag e then 1 else 0 : ℕ) = (F.filter (HasRoles tag)).card := by
    simp
  rw [sum_add_distrib, cgood] at take
  have sumUsed : ∑ v ∈ used, charge (tag v) = ∑ e ∈ F, ∑ v ∈ e, charge (tag v) :=
    sum_biUnion dis
  have all := sum_sdiff (f := fun v => charge (tag v)) (subset_univ used)
  rw [stock] at all
  have cardLe := card_le_univ used
  rw [cu,cV] at cardLe
  have qle : F.card ≤ M := by omega
  have gle : (F.filter (HasRoles tag)).card ≤ F.card := card_filter_le _ _
  have md := Nat.sub_add_cancel (gle.trans qle)
  have mq := Nat.sub_add_cancel qle
  have mun : 3*M-F.card*3 + F.card*3 = 3*M := Nat.sub_add_cancel cardLe
  have taken : (∑ e ∈ F, ∑ v ∈ e, charge (tag v)) ≤ F.card*8 + (F.filter (HasRoles tag)).card := by simpa using take
  change (∑ v ∈ univ \ used, charge (tag v)) + (∑ v ∈ used, charge (tag v)) = 9*M at all
  rw [sumUsed] at all
  omega

#print axioms edge_charge
#print axioms matching_loss
end Bin91

