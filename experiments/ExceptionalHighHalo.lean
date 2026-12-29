import HoleHaloBudget
open scoped BigOperators
namespace Erdos287
def shortPowerSite (x M K:ℕ):Prop :=
  ∃ m l p:ℕ,1≤m∧m≤K∧0<l∧p.Prime∧p^l≤M∧x=m*p^l

noncomputable def exceptionalHighHoles (A:Finset ℕ) (a M B K:ℕ):Finset ℕ := by
  classical
  exact (Finset.Icc a M\A).filter (fun x=>¬boundedPrimePowers x B∧¬shortPowerSite x M K)

theorem restored_site_avoiding_exception_halo (A P:Finset ℕ) (a M B K d:ℕ)
    (ha:0<a) (hd:a<d∧d<M) (hP:d∈P) (hs:boundedPrimePowers d B)
    (havoid:d∉holeHalo (exceptionalHighHoles A a M B K))
    (hprotect:∀ m l p:ℕ,∀ σ:ℤ,1≤m→m≤K→0<l→p.Prime→p^l≤M→(σ=1∨σ= -1)→
      (d:ℤ)+σ≠m*(p:ℤ)^l):
    d∈safeEvenReserve P (restoreLowSites A a M B) a M := by
  classical
  let H:=exceptionalHighHoles A a M B K
  have hfill:∀ x∈Finset.Icc a M,boundedPrimePowers x B→x∈restoreLowSites A a M B:=by
    intro x hx hs'
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,hs'⟩)
  have hneigh:∀ x∈Finset.Icc a M,((x:ℤ)=(d:ℤ)+1∨(x:ℤ)=(d:ℤ)-1)→
      x∉H→x∈restoreLowSites A a M B:=by
    intro x hx hxe hnot
    by_contra hn
    have hxa:x∉A:=fun h=>hn (Finset.mem_union_left _ h)
    have hxs:¬boundedPrimePowers x B:=fun h=>hn (hfill x hx h)
    have hshort:shortPowerSite x M K:=by
      by_contra hns
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx,hxa⟩,hxs,hns⟩)
    obtain ⟨m,l,p,hm,hmK,hl,hp,hpow,hEq⟩:=hshort
    have hEqZ:(x:ℤ)=(m:ℤ)*(p:ℤ)^l:=by exact_mod_cast hEq
    rcases hxe with h|h
    · exact hprotect m l p 1 hm hmK hl hp hpow (Or.inl rfl) (h.symm.trans hEqZ)
    · exact hprotect m l p (-1) hm hmK hl hp hpow (Or.inr rfl) (by linarith)
  have hn1:d-1∉H:=by
    intro h
    have he:d=(d-1)+1:=by omega
    exact havoid (Finset.mem_union_right _ (he ▸ Finset.mem_image_of_mem (fun x=>x+1) h))
  have hn2:d+1∉H:=by
    intro h
    have he:d=(d+1)-1:=by omega
    exact havoid (Finset.mem_union_left _ (Finset.mem_union_right _ (he ▸ Finset.mem_image_of_mem (fun x=>x-1) h)))
  apply Finset.mem_filter.mpr
  refine ⟨hP,hd.1,hd.2,hfill d (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) hs,?_,?_⟩
  · apply hneigh _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) _ hn1
    right
    omega
  · apply hneigh _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) _ hn2
    left
    omega

theorem exceptional_high_hole_has_long_factor (A:Finset ℕ) (a M B K x:ℕ)
    (ha:0<a) (hB:0<B) (hx:x∈exceptionalHighHoles A a M B K):
    ∃ p l m:ℕ,p.Prime∧0<l∧B<p^l∧p^l≤M∧K<m∧x=m*p^l := by
  classical
  obtain ⟨hH,hsm,hshort⟩:=Finset.mem_filter.mp hx
  obtain ⟨hI,hnot⟩:=Finset.mem_sdiff.mp hH
  have hpos:0<x:=ha.trans_le (Finset.mem_Icc.mp hI).1
  have hhi:x≤M:=(Finset.mem_Icc.mp hI).2
  unfold boundedPrimePowers at hsm
  push_neg at hsm
  obtain ⟨p,hp,hpB⟩:=hsm
  let l:=x.factorization p
  have hl:0<l:=by
    by_contra! hz
    have he:l=0:=by omega
    change B<p^l at hpB
    rw [he,pow_zero] at hpB
    omega
  have hd:p^l∣x:=(hp.pow_dvd_iff_le_factorization hpos.ne').mpr le_rfl
  let m:=x/p^l
  have hm:m*p^l=x:=Nat.div_mul_cancel hd
  have hm0:0<m:=Nat.div_pos (Nat.le_of_dvd hpos hd) (pow_pos hp.pos _)
  have hpow:p^l≤M:=(Nat.le_of_dvd hpos hd).trans hhi
  have hmK:K<m:=by
    by_contra! h
    exact hshort ⟨m,l,p,hm0,h,hl,hp,hpow,hm.symm⟩
  exact ⟨p,l,m,hp,hl,hpB,hpow,hmK,hm.symm⟩
#print axioms restored_site_avoiding_exception_halo
#print axioms exceptional_high_hole_has_long_factor
end Erdos287
