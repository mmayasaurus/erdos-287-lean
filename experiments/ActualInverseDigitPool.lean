import InverseCofactorCompact
import ActualHighPrimeNormalization
open scoped BigOperators
namespace Erdos287

/-- Clearing denominators at an ordinary prime row preserves
distinct cofactor residues, so a compact digit pool can be taken
from actual denominators rather than abstract residues. -/
theorem actual_inverse_weight_injective (M p:ℕ) [Fact p.Prime]
    (hpM:p≤M) (hh:M<p*p) (C:Finset ℕ)
    (hC:∀ j∈C,0<j ∧ j<p ∧ p*j≤M) :
    Set.InjOn (fun j:ℕ=>((Nat.lcmUpto M/(p*j):ℕ):ZMod p)) C ∧
      ∀ j∈C,((Nat.lcmUpto M/(p*j):ℕ):ZMod p)≠0 := by
  classical
  have hp:Nat.Prime p:=Fact.out
  obtain ⟨hdiv,hunit⟩:=high_prime_lcm_complement M p hp hpM hh
  have hu:((Nat.lcmUpto M/p:ℕ):ZMod p)≠0 := fun h=>hunit ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hw:∀ j∈C,((Nat.lcmUpto M/(p*j):ℕ):ZMod p)=((Nat.lcmUpto M/p:ℕ):ZMod p)*(j:ZMod p)⁻¹ := by
    intro j hj
    obtain ⟨hj0,hjp,hjM⟩:=hC j hj
    exact high_weight_inverse (Nat.lcmUpto M) p j hdiv hj0 hjp
      (Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨Nat.mul_pos hp.pos hj0,hjM⟩))
  have hne:∀ j∈C,(j:ZMod p)≠0 := by
    intro j hj he
    have hv:=congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (hC j hj).2.1,ZMod.val_zero] at hv
    exact (hC j hj).1.ne' hv
  constructor
  · intro i hi j hj he
    change ((Nat.lcmUpto M/(p*i):ℕ):ZMod p)=((Nat.lcmUpto M/(p*j):ℕ):ZMod p) at he
    rw [hw i hi,hw j hj] at he
    have h := mul_left_cancel₀ hu he
    have h' : (i:ZMod p)=(j:ZMod p) := inv_injective h
    have hv:=congrArg ZMod.val h'
    rwa [ZMod.val_natCast_of_lt (hC i hi).2.1,ZMod.val_natCast_of_lt (hC j hj).2.1] at hv
  · intro j hj
    rw [hw j hj]
    exact mul_ne_zero hu (inv_ne_zero (hne j hj))

/-- Actual inverse-cofactor reserve selection can be compressed
on a prime row, with an explicit bound on cleared integer cost. -/
theorem actual_inverse_compact_pool (M p:ℕ) [Fact p.Prime]
    (hpM:p≤M) (hh:M<p*p) (C F:Finset ℕ) (n k H:ℕ)
    (hC:∀ j∈C,0<j ∧ j<p ∧ p*j≤M)
    (hn:0<n) (hsize:2*k+F.card<C.card)
    (hcap:p≤1+n*(C.card-F.card-2*k))
    (hpow:p*(2*n)^k<2*(2*n+1)^k)
    (hH:∀ j∈C,Nat.lcmUpto M/(p*j)≤H) :
    ∃ R⊆C\F,R.card≤2*k ∧ ∀ r<p,∃ S⊆R,(∑ j∈S,Nat.lcmUpto M/(p*j))%p=r ∧
      ∑ j∈S,Nat.lcmUpto M/(p*j)≤2*k*H := by
  obtain ⟨hinj,hnz⟩:=actual_inverse_weight_injective M p hpM hh C hC
  exact blocked_compact_digit_pool p Fact.out C F _ n k H hn hsize hcap hpow hinj hnz hH
#print axioms actual_inverse_weight_injective
#print axioms actual_inverse_compact_pool
end Erdos287
