import ThresholdLCMDivisor
import ProtectedMultiplierPower
import SparseSafeReserve
open scoped BigOperators
namespace Erdos287
/-- Fill every low-layer hole without changing the high quotient.
This also preserves the gap constraint because we only add sites. -/
noncomputable def restoreLowSites (A:Finset ℕ) (a M B:ℕ):Finset ℕ := by
  classical
  exact
  A ∪ ((Finset.Icc a M).filter (fun d=>boundedPrimePowers d B))

theorem restore_low_sites_properties (A:Finset ℕ) (a M B:ℕ)
    (ha:0<a) (hB:B≤M) (hA:A⊆Finset.Icc a M)
    (hg:compactGapSafe A a M)
    (hpass:Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d):
    let A':=restoreLowSites A a M B
    A⊆A' ∧ A'⊆Finset.Icc a M ∧ compactGapSafe A' a M ∧
    (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A',Nat.lcmUpto M/d) ∧
    ∀ d∈Finset.Icc a M,boundedPrimePowers d B→d∈A' := by
  classical
  let L:=(Finset.Icc a M).filter (fun d=>boundedPrimePowers d B)
  let A':=A∪L
  have hsub:A⊆A':=Finset.subset_union_left
  have hb:A'⊆Finset.Icc a M:=Finset.union_subset hA (Finset.filter_subset _ _)
  have hg':compactGapSafe A' a M:=by
    refine ⟨hsub hg.1,hsub hg.2.1,?_⟩
    intro i hi hj
    exact (hg.2.2 i hi hj).imp (fun h=>hsub h) (fun h=>hsub h)
  have he:Disjoint A (L\A):=Finset.disjoint_left.mpr (fun _ h1 h2=>(Finset.mem_sdiff.mp h2).2 h1)
  have hEq:A'=A∪(L\A):=by ext d;simp [A'] <;> tauto
  have hd:Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈L\A,Nat.lcmUpto M/d:=by
    apply Finset.dvd_sum
    intro d hd
    obtain ⟨hI,hs⟩:=Finset.mem_filter.mp (Finset.mem_sdiff.mp hd).1
    have hI':=Finset.mem_Icc.mp hI
    exact threshold_lcm_preserved M B d hB ⟨ha.trans_le hI'.1,hI'.2⟩ hs
  refine ⟨hsub,hb,hg',?_,?_⟩
  · change Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A',Nat.lcmUpto M/d
    rw [hEq,Finset.sum_union he]
    exact dvd_add hpass hd
  · intro d hd hsm
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hd,hsm⟩)

theorem restored_protected_site_safe (A P:Finset ℕ) (a M B K d:ℕ)
    (ha:0<a) (hd:a<d∧d<M) (hP:d∈P) (hs:boundedPrimePowers d B)
    (hshort:∀ x∈Finset.Icc a M,x∉A→¬boundedPrimePowers x B→
      ∃ m l p:ℕ,1≤m∧m≤K∧0<l∧p.Prime∧p^l≤M∧x=m*p^l)
    (hprotect:∀ m l p:ℕ,∀ σ:ℤ,1≤m→m≤K→0<l→p.Prime→p^l≤M→(σ=1∨σ= -1)→
      (d:ℤ)+σ≠m*(p:ℤ)^l):
    d∈safeEvenReserve P (restoreLowSites A a M B) a M := by
  classical
  have hfill:∀ x∈Finset.Icc a M,boundedPrimePowers x B→ x∈restoreLowSites A a M B:=by
    intro x hx hs'
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,hs'⟩)
  have hneigh:∀ x∈Finset.Icc a M,((x:ℤ)=(d:ℤ)+1∨(x:ℤ)=(d:ℤ)-1)→
      x∈restoreLowSites A a M B:=by
    intro x hx hxe
    by_contra! hn
    have hxa:x∉A:=fun h=>hn (Finset.mem_union_left _ h)
    have hxs:¬boundedPrimePowers x B:=fun h=>hn (hfill x hx h)
    obtain ⟨m,l,p,hm,hmK,hl,hp,hpow,hEq⟩:=hshort x hx hxa hxs
    have hEqZ:(x:ℤ)=(m:ℤ)*(p:ℤ)^l:=by exact_mod_cast hEq
    rcases hxe with h|h
    · exact hprotect m l p 1 hm hmK hl hp hpow (Or.inl rfl) (h.symm.trans hEqZ)
    · exact hprotect m l p (-1) hm hmK hl hp hpow (Or.inr rfl) (by linarith)
  apply Finset.mem_filter.mpr
  refine ⟨hP,hd.1,hd.2,hfill d (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) hs,?_,?_⟩
  · apply hneigh _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    right
    omega
  · apply hneigh _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    left
    omega
#print axioms restore_low_sites_properties
#print axioms restored_protected_site_safe
end Erdos287
