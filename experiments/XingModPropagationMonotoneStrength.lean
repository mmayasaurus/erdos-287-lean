import XingModRejectStronger
import XingPropagationFixedPoint
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- On consistent input pins, the exact method never retains a site
that the interval method rejects. -/
theorem xing_mod_domain_subset (P U:Finset ℕ) (a Y M J:ℕ) (hPU:P⊆U):
    (xingModPropagate P U a Y M J).2⊆(xingPropagate P U a Y M J).2:=by
  intro n hn
  obtain ⟨hnU,hnok⟩:=Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨hnU,fun hbad=>hnok
    (xing_interval_reject_implies_mod (insert n P) U Y M J (Finset.insert_subset_iff.mpr ⟨hnU,hPU⟩) hbad)⟩

/-- Among sites not already rejected by the exact method,
every interval-forced pin is also forced by exact modular reachability. -/
theorem xing_mod_pin_contains (P U:Finset ℕ) (a Y M J:ℕ)
    (hPU:P⊆U):
    ((xingPropagate P U a Y M J).1∩(xingModPropagate P U a Y M J).2)⊆(xingModPropagate P U a Y M J).1 := by
  let V:=(xingPropagate P U a Y M J).2
  let W:=(xingModPropagate P U a Y M J).2
  have hWV:W⊆V:=xing_mod_domain_subset P U a Y M J hPU
  intro n hn
  obtain ⟨hn,hnW⟩:=Finset.mem_inter.mp hn
  rcases Finset.mem_union.mp hn with h|h
  · rcases Finset.mem_union.mp h with hp|hp
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hp)
    · have hV:n∈V:=(Finset.mem_filter.mp hp).1
      have hbad:xingCanReject P (U.erase n) Y M J:=(Finset.mem_filter.mp hp).2
      by_cases hnP:n∈P
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hnP)
      · have hPU':P⊆U.erase n:=fun m hm=>Finset.mem_erase.mpr ⟨fun h=>hnP (h ▸ hm),hPU hm⟩
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnW,xing_interval_reject_implies_mod P (U.erase n) Y M J hPU' hbad⟩))
  · unfold xingForcedNeighbors at h
    obtain ⟨hn',hi⟩:=Finset.mem_inter.mp h
    obtain ⟨m,hm,hmn⟩:=Finset.mem_biUnion.mp hn'
    apply Finset.mem_union_right
    apply Finset.mem_inter.mpr
    exact ⟨Finset.mem_biUnion.mpr ⟨m,Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hm).1,fun hw=>(Finset.mem_sdiff.mp hm).2 (hWV hw)⟩,hmn⟩,hi⟩

#print axioms xing_mod_domain_subset
#print axioms xing_mod_pin_contains
end Erdos287
