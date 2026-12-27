import PrimeCofactorCollision
import CompositeIntegerStep
open scoped BigOperators
namespace Erdos287

/-- Same-residue subsets can be completed using the same outside
compensating set, preserving their signed difference exactly. -/
theorem common_modular_compensation (J A B:Finset ℕ) (p:ℕ) (w:ℕ→ZMod p) (t:ZMod p)
    (hA:A⊆J) (hB:B⊆J)
    (he:∑ j∈A,w j=∑ j∈B,w j)
    (hc:∀ r:ZMod p,∃ T⊆J\(A∪B),∑ j∈T,w j=r):
    ∃ T⊆J\(A∪B),(∑ j∈A∪T,w j)=t ∧ (∑ j∈B∪T,w j)=t ∧
      ∀ v:ℕ→ℤ,(∑ j∈A∪T,v j)-(∑ j∈B∪T,v j)=(∑ j∈A,v j)-(∑ j∈B,v j) := by
  classical
  obtain ⟨T,hT,hres⟩:=hc (t-∑ j∈A,w j)
  have hdA:Disjoint A T:=Finset.disjoint_left.mpr (fun j hj ht=>(Finset.mem_sdiff.mp (hT ht)).2 (Finset.mem_union_left _ hj))
  have hdB:Disjoint B T:=Finset.disjoint_left.mpr (fun j hj ht=>(Finset.mem_sdiff.mp (hT ht)).2 (Finset.mem_union_right _ hj))
  refine ⟨T,hT,?_,?_,?_⟩
  · rw [Finset.sum_union hdA,hres];abel
  · rw [Finset.sum_union hdB,hres,←he];abel
  · intro v
    rw [Finset.sum_union hdA,Finset.sum_union hdB]
    ring

/-- For the actual normalized integer menu, a compensated collision
provides a difference equal to the signed cleared mass divided by p. -/
theorem normalized_collision_gcd (J A B:Finset ℕ) (p:ℕ) (w:ℕ→ℤ) (F r:ℤ)
    (hp:0<p) (hA:A⊆J) (hB:B⊆J)
    (he:∑ j∈A,(w j:ZMod p)=∑ j∈B,(w j:ZMod p))
    (hc:∀ b:ZMod p,∃ T⊆J\(A∪B),∑ j∈T,(w j:ZMod p)=b) :
    ∃ u∈normalizedNumeratorMenu J w F p,∃ v∈normalizedNumeratorMenu J w F p,
      (p:ℤ)*(u-v)=(∑ j∈A,w j)-(∑ j∈B,w j) := by
  classical
  obtain ⟨T,hT,hAs,hBs,hpres⟩:=common_modular_compensation J A B p (fun j=>(w j:ZMod p)) (-(F:ZMod p)) hA hB he hc
  have hdivA:(p:ℤ)∣F+∑ j∈A∪T,w j:=by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast;rw [hAs];ring
  have hdivB:(p:ℤ)∣F+∑ j∈B∪T,w j:=by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast;rw [hBs];ring
  obtain ⟨u,hu⟩:=hdivA
  obtain ⟨v,hv⟩:=hdivB
  have hp0:(p:ℤ)≠0:=by exact_mod_cast hp.ne'
  have ht:T⊆J:=hT.trans Finset.sdiff_subset
  refine ⟨u,normalized_menu_mem J _ w F p u hp0 (Finset.union_subset hA ht) hu,
    v,normalized_menu_mem J _ w F p v hp0 (Finset.union_subset hB ht) hv,?_⟩
  have hh:=hpres w
  linear_combination -hu+hv+hh
#print axioms common_modular_compensation
#print axioms normalized_collision_gcd
end Erdos287
