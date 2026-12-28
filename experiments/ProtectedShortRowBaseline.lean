import IndependentGapGeometry
import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 100000
set_option maxRecDepth 2000
/-- A gap-safe starting pattern whose omitted sites are confined to
short prime-power rows automatically retains the neighbors of a
protected repair site. No independence hypothesis on the holes. -/
theorem protected_neighbors_in_short_row_baseline (a M d K:ℕ) (B:Finset ℕ)
    (hlo:a<d) (hhi:d<M)
    (hholes:∀ x∈Finset.Icc a M,x∉B→
      ∃ m j r:ℕ,1≤m∧m≤K∧0<j∧r.Prime∧r^j≤M∧x=m*r^j)
    (hSafe:∀ m j r:ℕ,∀ σ:ℤ,1≤m → m≤K → 0<j → r.Prime → r^j≤M → (σ=1∨σ= -1) →
       (d:ℤ)+σ ≠ m*(r:ℤ)^j):
    d-1∈B∧d+1∈B := by
  have hd:1≤d:=by omega
  constructor
  · by_contra h
    have hmemb:d-1∈Finset.Icc a M:=Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    obtain ⟨m,j,r,hm,hmK,hj,hr,hM,he⟩:=hholes (d-1) hmemb h
    apply hSafe m j r (-1) hm hmK hj hr hM (Or.inr rfl)
    have hcast:=congrArg (fun x:ℕ=>(x:ℤ)) he
    push_cast [Nat.cast_sub hd] at hcast
    omega
  · by_contra h
    have hmemb:d+1∈Finset.Icc a M:=Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    obtain ⟨m,j,r,hm,hmK,hj,hr,hM,he⟩:=hholes (d+1) hmemb h
    apply hSafe m j r 1 hm hmK hj hr hM (Or.inl rfl)
    exact_mod_cast he

/-- A reserve can be used in the previous triangular gap-preserving
repair theorem once the short-row baseline exists. All even
protected sites may be toggled independently, including dyadic ones. -/
theorem protected_short_row_toggle (a M K:ℕ) (B T:Finset ℕ)
    (ha:0<a) (hB:B⊆Finset.Icc a M) (hg:gapSafe B a M)
    (hholes:∀ x∈Finset.Icc a M,x∉B→
      ∃ m j r:ℕ,1≤m∧m≤K∧0<j∧r.Prime∧r^j≤M∧x=m*r^j)
    (hT:∀ d∈T,a<d∧d<M∧d%2=0∧
      ∀ m j r:ℕ,∀ σ:ℤ,1≤m → m≤K → 0<j → r.Prime → r^j≤M → (σ=1∨σ= -1) →
       (d:ℤ)+σ ≠ m*(r:ℤ)^j):
    ((B\T)∪(T\B))⊆Finset.Icc a M∧gapSafe (((B\T)∪(T\B))) a M := by
  have hgeo:∀ d∈T,a<d∧d<M∧d%2=0∧d-1∈B∧d+1∈B:=by
    intro d hd
    obtain ⟨hlo,hhi,hpar,hSafe⟩:=hT d hd
    have hh:=protected_neighbors_in_short_row_baseline a M d K B hlo hhi hholes hSafe
    exact ⟨hlo,hhi,hpar,by simpa using hh.1,by simpa using hh.2⟩
  classical
  have hsub:T⊆Finset.Icc a M:=by
    intro d hd
    exact Finset.mem_Icc.mpr ⟨(hgeo d hd).1.le,(hgeo d hd).2.1.le⟩
  have hkeep:∀ d∈B,d∉T→d∈((B\T)∪(T\B)):=by
    intro d hd ht
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hd,ht⟩)
  have hodd:∀ d:ℕ,d%2=1→d∉T:=fun d h hd=>by have :=(hgeo d hd).2.2.1;omega
  refine ⟨Finset.union_subset (Finset.sdiff_subset.trans hB) (Finset.sdiff_subset.trans hsub),?_,?_,?_⟩
  · exact hkeep a hg.1 (fun hd=>lt_irrefl a (hgeo a hd).1)
  · exact hkeep M hg.2.1 (fun hd=>lt_irrefl M (hgeo M hd).2.1)
  · intro d hd hm
    by_cases h:d∈T
    · have hh:=hgeo d h
      exact Or.inr (hkeep (d+1) hh.2.2.2.2 (hodd _ (by omega)))
    · by_cases h':d+1∈T
      · have hh:=hgeo (d+1) h'
        have he:d+1-1=d:=by omega
        exact Or.inl (hkeep d (he ▸ hh.2.2.2.1) h)
      · exact (hg.2.2 d hd hm).imp (fun hd'=>hkeep d hd' h) (fun hd'=>hkeep (d+1) hd' h')
#print axioms protected_neighbors_in_short_row_baseline
#print axioms protected_short_row_toggle
end Erdos287
