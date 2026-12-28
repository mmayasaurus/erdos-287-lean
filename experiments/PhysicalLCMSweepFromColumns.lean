import PhysicalLCMSweep
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000
/-- The column descriptions and the short-row baseline guarantee
all the geometric and per-row target conditions of the LCM sweep.
Only the compatibility of the initial high digits and the prefix
of layers are additional arithmetic hypotheses. -/
theorem physical_lcm_sweep_from_columns (n a M D K:ℕ) (A:Finset ℕ)
    (J:Fin n→Finset ℕ) (s p j:Fin n→ℕ)
    (hD:0<D) (hinit:D∣∑ d∈A,Nat.lcmUpto M/d)
    (hA:A⊆Finset.Icc a M) (hg:compactGapSafe A a M)
    (hholes:∀ x∈Finset.Icc a M,x∉A→
      ∃ m k r:ℕ,1≤m∧m≤K∧0<k∧r.Prime∧r^k≤M∧x=m*r^k)
    (hp:∀ i,(p i).Prime) (hj:∀ i,0<j i∧j i≤Nat.log (p i) M)
    (hs:∀ i,0<s i)
    (horder:∀ i k:Fin n,i<k→p k^j k<p i^j i)
    (hcol:∀ i,∀ q∈J i,0<q∧(s i*q).Coprime (p i)∧
      a<p i^j i*(s i*q)∧p i^j i*(s i*q)<M∧(p i^j i*(s i*q))%2=0∧
      (p i^j i*(s i*q)).factorization (p i)=j i∧
      (∀ r:ℕ,r.Prime → r ≠ p i → r^((p i^j i*(s i*q)).factorization r)<p i^j i)∧
      (∀ m k r:ℕ,∀ σ:ℤ,1≤m→ m≤K→ 0<k→ r.Prime→ r^k≤M→(σ=1∨σ= -1)→
        ((p i^j i*(s i*q):ℕ):ℤ)+σ ≠ m*(r:ℤ)^k))
    (hpres:∀ i,∀ q∈J i,D∣Nat.lcmUpto M/(p i^j i*(s i*q)))
    (hprefix:∀ i:Fin n,p i^(Nat.log (p i) M-j i)∣D ∨
      ∃ k:Fin n,k < i ∧ p k=p i ∧ j k=j i+1)
    (hfull:∀ i,∀ t:ZMod (p i^j i),∃ S⊆J i,
      ∑ q∈S,((s i*q:ℕ):ZMod (p i^j i))⁻¹=t):
    ∃ T⊆Finset.univ.biUnion (fun i=> (J i).image (fun q=>p i^j i*(s i*q))),
      compactGapSafe (compactToggleSites A T) a M ∧
      D∣∑ d∈compactToggleSites A T,Nat.lcmUpto M/d ∧
      ∀ i,p i^(Nat.log (p i) M-j i+1)∣∑ d∈compactToggleSites A T,Nat.lcmUpto M/d := by
  let P:Fin n→Finset ℕ:=fun i=>(J i).image (fun q=>p i^j i*(s i*q))
  apply physical_lcm_sweep n a M D A P p j hD hinit ?_ hA hg hp hj horder ?_ ?_ hprefix ?_
  · intro i d hd
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hd
    exact hpres i q hq
  · intro i d hd
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hd
    obtain ⟨_,_,hlo,hhi,_,he,hsmall,_⟩:=hcol i q hq
    exact ⟨by omega,hhi.le,he,hsmall⟩
  · intro i d hd
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hd
    obtain ⟨_,_,hlo,hhi,hpar,_,_,hSafe⟩:=hcol i q hq
    obtain ⟨h1,h2⟩:=protected_neighbors_in_short_row_baseline a M _ K A hlo hhi hholes hSafe
    exact ⟨hlo,hhi,hpar,h1,h2⟩
  · intro i
    exact physical_lcm_digit_menu M (p i) (j i) (s i) (hp i) (hj i).1 (hs i) (hj i).2 (J i)
      (fun q hq=>by obtain ⟨h0,hcop,_,hhi,_⟩:=hcol i q hq;exact ⟨h0,hcop,hhi.le⟩) (hfull i)

#print axioms physical_lcm_sweep_from_columns
end Erdos287
