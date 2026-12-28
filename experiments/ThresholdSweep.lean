import ThresholdBaseline
import PhysicalLCMSweepFromColumns
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000
/-- The cutoff quotient replaces the abstract initial divisor:
restoring its inactive sites gives the short-row baseline,
and all actual band carriers preserve it automatically. -/
theorem threshold_sweep_from_high_test (n a M B K C:ℕ) (A:Finset ℕ)
    (J:Fin n→Finset ℕ) (s p j:Fin n→ℕ)
    (hB:B≤M) (ha:0<a) (hK:M≤K*B)
    (hCB:C≤B)
    (hinit:Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d)
    (hA:A⊆Finset.Icc a M) (hg:compactGapSafe A a M)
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
    ∃ S⊆Finset.Icc a M,compactGapSafe S a M ∧
      (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈S,Nat.lcmUpto M/d) ∧
      ∀ i,p i^(Nat.log (p i) M-j i+1)∣∑ d∈S,Nat.lcmUpto M/d := by
  obtain ⟨A',hA',_,hg',hinit',hholes⟩:=threshold_baseline_of_high_test M B a K hB ha hK A hA hg hinit
  let D:=Nat.lcmUpto M/Nat.lcmUpto B
  have hpres:∀ i,∀ q∈J i,D∣Nat.lcmUpto M/(p i^j i*(s i*q)):=by
    intro i q hq
    obtain ⟨_,_,hlo,hhi,_,he,hsmall,_⟩:=hcol i q hq
    apply threshold_lcm_preserved M B _ hB ⟨by omega,hhi.le⟩
    intro r hr
    by_cases h:r=p i
    · subst r;rw [he];exact (hband i).2
    · exact (hsmall r hr h).le.trans (hband i).2
  have hprefix:∀ i:Fin n,p i^(Nat.log (p i) M-j i)∣D ∨
      ∃ k:Fin n,k < i ∧ p k=p i ∧ j k=j i+1:=by
    intro i
    by_cases hnext:B<p i^(j i+1)
    · exact Or.inl (threshold_prefix_automatic M B (p i) (j i) hB (hp i) (hj i).1 (hband i).2 hnext)
    · have hgt:p i^j i<p i^(j i+1):=Nat.pow_lt_pow_right (hp i).one_lt (by omega)
      obtain ⟨k,hpk,hjk⟩:=hcover (p i) (j i+1) (hp i) (by omega)
        ((hband i).1.trans hgt) (by omega)
      refine Or.inr ⟨k,?_,hpk,hjk⟩
      by_contra! hki
      rcases lt_or_eq_of_le hki with h|h
      · have hh:=horder i k h
        rw [hpk,hjk] at hh
        omega
      · subst k;omega
  obtain ⟨T,hT,hgap,hD',hpass⟩:=physical_lcm_sweep_from_columns n a M D K A' J s p j
    (threshold_lcm_divisor_pos M B hB) hinit' hA' hg' hholes hp hj hs horder hcol hpres hprefix hfull
  have hTI:T⊆Finset.Icc a M:=by
    intro d hd
    obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp (hT hd)
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hi
    obtain ⟨_,_,hlo,hhi,_⟩:=hcol i q hq
    exact Finset.mem_Icc.mpr ⟨hlo.le,hhi.le⟩
  have hSI:compactToggleSites A' T⊆Finset.Icc a M:=
    Finset.union_subset (Finset.sdiff_subset.trans hA') (Finset.sdiff_subset.trans hTI)
  exact ⟨compactToggleSites A' T,hSI,hgap,hD',hpass⟩

#print axioms threshold_sweep_from_high_test
end Erdos287
