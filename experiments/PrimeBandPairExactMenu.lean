import PrimeBandPairSweepMenu
import GlobalPairExactTarget
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 1200000
/-- Conditional exact counterexample construction: after the
given protected pair sweep, the residual grid spacing exceeds
the whole possible mass error. No initial compatibility,
pair supply, or grid-size assumption is hidden. -/
theorem prime_band_pair_exact_menu (n a M B C K:ℕ) (A P:Finset ℕ)
    (E:Fin n→Finset (ℕ×ℕ)) (p j:Fin n→ℕ)
    (ha:0<a)(hM:0<M)(hB:B≤M)(hCB:C≤B)
    (hA:A⊆Finset.Icc a M)(hg:compactGapSafe A a M)
    (hP:P⊆Finset.Icc a M)(hpar:∀ x∈P,x%2=0)
    (hsmooth:∀ x∈P,boundedPrimePowers x B)
    (hpass:Nat.lcmUpto M/Nat.lcmUpto B∣∑ x∈A,Nat.lcmUpto M/x)
    (hE:∀ v∈Finset.univ.biUnion E,v.1∈safeEvenReserve P A a M∧v.2∈safeEvenReserve P A a M∧v.1<v.2∧v.2-v.1<K)
    (hdis:(↑(Finset.univ.biUnion E):Set (ℕ×ℕ)).PairwiseDisjoint (fun v=>({v.1,v.2}:Finset ℕ)))
    (hrowdis:∀ i k,i≠k→Disjoint (E i) (E k))
    (hp:∀ i,(p i).Prime)(hj:∀ i,0<j i∧j i≤Nat.log (p i) M)
    (hband:∀ i,C < p i^j i∧p i^j i≤B)
    (hcover:∀ r k:ℕ,r.Prime → 0<k → C < r^k → r^k≤B → ∃ i,p i=r∧j i=k)
    (horder:∀ i k:Fin n,i < k → p k^j k < p i^j i)
    (hval:∀ i k,i < k → ∀ v∈E k,v.1.factorization (p i)<j i∧v.2.factorization (p i)<j i)
    (hdiv:∀ i,∀ v∈E i,(↑(p i^(Nat.log (p i) M-j i):ℕ):ℤ)∣
      ((Nat.lcmUpto M/v.1:ℕ):ℤ)-(Nat.lcmUpto M/v.2:ℕ))
    (hfull:∀ i,∀ t:ZMod (p i),∃ F⊆E i,∑ v∈F,(↑((((Nat.lcmUpto M/v.1:ℕ):ℤ)-(Nat.lcmUpto M/v.2:ℕ))/(p i^(Nat.log (p i) M-j i):ℕ)):ZMod (p i))=t)
    (hbaseLo:1≤(∑ x∈A,(1:ℚ)/x)-(∑ v∈Finset.univ.biUnion E,(1:ℚ)/v.2))
    (hbaseHi:(∑ x∈A,(1:ℚ)/x)-(∑ v∈Finset.univ.biUnion E,(1:ℚ)/v.2)≤
      1+((Finset.univ.biUnion E).card:ℚ)*K/(a:ℚ)^2)
    (hgrid:(Finset.univ.biUnion E).card*K*Nat.lcmUpto C<a^2):
    ∃ S⊆A,compactGapSafe S a M∧∑ x∈S,(1:ℚ)/x=1 := by
  obtain ⟨S,hS,hg',hp',_,hl,hu⟩:=prime_band_pair_sweep_menu n a M B C K A P E p j ha hM hB hCB hA hg hP hpar hsmooth hpass hE hdis hrowdis hp hj hband hcover horder hval hdiv hfull
  refine ⟨S,hS,hg',?_⟩
  apply repaired_mass_exact_grid S a M C K (Finset.univ.biUnion E).card ha (hCB.trans hB) (hS.trans hA) hp' _ hgrid
  rw [abs_le]
  exact ⟨by linarith,by linarith⟩
#print axioms prime_band_pair_exact_menu
end Erdos287
