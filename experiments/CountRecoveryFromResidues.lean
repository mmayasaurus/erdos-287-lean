module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
@[expose] public section
namespace Erdos287
open Finset
/-- A vector of nonnegative counts is uniquely determined by
residues modulo q and total mass if the true counts are all below q.
This is the last step of Rosa's low-bit recovery strategy. -/
theorem counts_recover_from_lowbits (I : Finset ℕ) (q : ℕ)
    (K N : ℕ→ℕ) (hq : 0<q)
    (hbound : ∀ i∈I,K i<q)
    (hmod : ∀ i∈I,N i%q=K i%q)
    (hsum : (∑ i∈I,N i)=(∑ i∈I,K i)) :
    ∀ i∈I,N i=K i := by
  have hle : ∀ i∈I,K i≤N i := by
    intro i hi
    have h := hmod i hi
    rw [Nat.mod_eq_of_lt (hbound i hi)] at h
    exact h ▸ Nat.mod_le _ _
  intro i hi
  by_contra hne
  have hlt : K i<N i := lt_of_le_of_ne (hle i hi) (Ne.symm hne)
  have hh : (∑ j∈I,K j)<∑ j∈I,N j := sum_lt_sum hle ⟨i,hi,hlt⟩
  omega
#print axioms counts_recover_from_lowbits
end Erdos287
