import ThresholdSweep
import ThresholdSweepTarget
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000
/-- A finite high-congruence lift across an entire protected band.
The lower cutoff test implies the upper cutoff test automatically;
the reverse follows from the physical repair construction. -/
theorem threshold_lifting_from_columns (n a M B K C:ℕ)
    (J:Fin n→Finset ℕ) (s p j:Fin n→ℕ)
    (hB:B≤M) (ha:0<a) (hK:M≤K*B)
    (hCB:C≤B)
    (hp:∀ i,(p i).Prime) (hj:∀ i,0<j i∧j i≤Nat.log (p i) M)
    (hband:∀ i,C<p i^j i∧p i^j i≤B)
    (hcover:∀ r k:ℕ,r.Prime→ 0<k→ C<r^k→ r^k≤B→∃ i,p i=r∧j i=k)
    (hs:∀ i,0<s i)
    (horder:∀ i k:Fin n,i<k→p k^j k<p i^j i)
    (hcol:∀ i,∀ q∈J i,0<q∧(s i*q).Coprime (p i)∧
      a<p i^j i*(s i*q)∧p i^j i*(s i*q)<M∧(p i^j i*(s i*q))%2=0∧
      (p i^j i*(s i*q)).factorization (p i)=j i∧
      (∀ r:ℕ,r.Prime → r ≠ p i → r^((p i^j i*(s i*q)).factorization r)<p i^j i)∧
      (∀ m k r:ℕ,∀ σ:ℤ,1≤m→ m≤K→ 0<k→ r.Prime→ r^k≤M→(σ=1∨σ= -1)→
        ((p i^j i*(s i*q):ℕ):ℤ)+σ ≠ m*(r:ℤ)^k))
    (hfull:∀ i,∀ t:ZMod (p i^j i),∃ S⊆J i,
      ∑ q∈S,((s i*q:ℕ):ZMod (p i^j i))⁻¹=t):
    (∃ A⊆Finset.Icc a M,compactGapSafe A a M ∧
      Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d) →
    ∃ S⊆Finset.Icc a M,compactGapSafe S a M ∧
      Nat.lcmUpto M/Nat.lcmUpto C∣∑ d∈S,Nat.lcmUpto M/d := by
  rintro ⟨A,hA,hg,hinit⟩
  obtain ⟨S,hSI,hg',hD,hpass⟩:=threshold_sweep_from_high_test n a M B K C A J s p j
    hB ha hK hCB hinit hA hg hp hj hband hcover hs horder hcol hfull
  refine ⟨S,hSI,hg',threshold_band_divisibility M B C _ hB hCB hD ?_⟩
  intro r k hr hk hlo hhi
  obtain ⟨i,hi,hj'⟩:=hcover r k hr hk hlo hhi
  have hh:=hpass i
  rwa [hi,hj'] at hh

#print axioms threshold_lifting_from_columns
end Erdos287
