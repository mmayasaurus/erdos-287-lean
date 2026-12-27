import CoreGridPinning171
open scoped BigOperators
namespace Erdos287

theorem debt171_unique_owner (n p q:ℕ) (hn:n∈Finset.Icc 26 171)
    (hp:p∈debt171Rows) (hq:q∈debt171Rows) (hpd:p∣n) (hqd:q∣n):p=q:=by
  have h:∀ n∈Finset.Icc 26 171,∀ p∈debt171Rows,∀ q∈debt171Rows,p∣n→q∣n→p=q:=by decide +kernel
  exact h n hn p hp q hq hpd hqd

theorem debt171_partition_mass (S:Finset ℕ) (hS:S⊆Finset.Icc 26 171) :
    (∑ p∈debt171Rows,gridMass (S.filter (fun n=>p∣n)))+gridMass (debt171Core S)=gridMass S:=by
  classical
  let R:=fun p:ℕ=>S.filter (fun n=>p∣n)
  let U:=debt171Rows.biUnion R
  have hd:(debt171Rows : Set ℕ).PairwiseDisjoint R:=by
    intro p hp q hq hne
    apply Finset.disjoint_left.mpr
    intro n hn1 hn2
    have h1:=Finset.mem_filter.mp hn1
    have h2:=Finset.mem_filter.mp hn2
    exact hne (debt171_unique_owner n p q (hS h1.1) hp hq h1.2 h2.2)
  have hU:U⊆S:=by
    intro n hn
    obtain ⟨p,hp,hpn⟩:=Finset.mem_biUnion.mp hn
    exact (Finset.mem_filter.mp hpn).1
  have he:S\U=debt171Core S:=by
    ext n
    simp only [U,debt171Core,Finset.mem_sdiff,Finset.mem_biUnion,R,Finset.mem_filter]
    constructor
    · rintro ⟨hn,hnot⟩
      exact ⟨hn,fun p hp hd=>hnot ⟨p,hp,hn,hd⟩⟩
    · rintro ⟨hn,hall⟩
      refine ⟨hn,?_⟩
      rintro ⟨p,hp,_,hd⟩
      exact hall p hp hd
  have hsum:(∑ p∈debt171Rows,gridMass (R p))=gridMass U:=by
    unfold gridMass U
    rw [Finset.sum_biUnion hd]
  change (∑ p∈debt171Rows,gridMass (R p))+gridMass (debt171Core S)=gridMass S
  rw [hsum,←he]
  unfold gridMass
  have hh:=Finset.sum_sdiff (f:=fun n:ℕ=>(1:ℚ)/n) hU
  linarith

theorem debt171_core_interval_exclusion (S:Finset ℕ)
    (hS:S⊆Finset.Icc 26 171) (hg:gapSafe S 26 171) (hs:gridMass S=1)
    (hlo:2357/2520-1/10000≤gridMass (debt171Core S))
    (hhi:gridMass (debt171Core S)≤2357/2520+1/10000):False:=
  debt171_core_pins_exclusion S hS hg hs ((debt171_partition_mass S hS).trans hs) hlo hhi
#print axioms debt171_partition_mass
#print axioms debt171_core_interval_exclusion
end Erdos287
