module
public import DilatedReserve
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
@[expose] public section
namespace Erdos287
open Finset
/-- If there are more disjoint saturated reserves than pinned sites,
then any prescribed inclusion/exclusion pattern can be repaired modulo
p by touching only a reserve avoiding all pins. -/
theorem reserve_repair_with_pins (I P T : Finset ℕ) (R : ℕ→Finset ℕ)
    (p : ℕ) (w : ℕ→ℕ)
    (hp : 0<p)
    (hd : ∀ i∈I,∀ j∈I,i≠j → Disjoint (R i) (R j))
    (hcard : P.card<I.card)
    (hsat : ∀ i∈I,∀ r<p,∃ S⊆R i,(∑ x∈S,w x)%p=r) :
    ∃ i∈I, ∃ S⊆R i,
      Disjoint S P ∧ p∣(∑ x∈(T\R i),w x)+(∑ x∈S,w x) := by
  classical
  obtain ⟨i,hi,hdis⟩ := untouched_reserve I P R hd hcard
  let k := ∑ x∈(T\R i),w x
  let r := (p-k%p)%p
  have hr : r<p := Nat.mod_lt _ hp
  obtain ⟨S,hS,hmod⟩ := hsat i hi r hr
  refine ⟨i,hi,S,hS,hdis.mono_left hS,?_⟩
  apply Nat.dvd_iff_mod_eq_zero.mpr
  change (k+∑ x∈S,w x)%p=0
  rw [Nat.add_mod,hmod]
  dsimp [r]
  have hk := Nat.mod_lt k hp
  by_cases he : k%p=0
  · simp [he]
  · have hlt : p-k%p<p := by omega
    rw [Nat.mod_eq_of_lt hlt]
    rw [show k%p+(p-k%p)=p by omega,Nat.mod_self]
#print axioms reserve_repair_with_pins
end Erdos287
