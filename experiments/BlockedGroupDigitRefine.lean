import BlockedResidueRobustness
import BoundedDigitRefine
open scoped BigOperators
namespace Erdos287

/-- For disjoint blocks, all blocked sites collectively reduce the
total distinct-choice budget by at most |F|, not |F| per block. -/
theorem blocked_group_budget (L:List (Finset ℕ)) (F:Finset ℕ)
    (hd:L.Pairwise Disjoint) :
    (L.map Finset.card).sum≤((L.map (fun C=>C\F)).map Finset.card).sum+F.card := by
  classical
  induction L generalizing F with
  | nil=>simp
  | cons C L ih=>
    have hp:=List.pairwise_cons.mp hd
    have htail:=ih (F\C) hp.2
    have he : L.map (fun D=>D\(F\C))=L.map (fun D=>D\F) := by
      apply List.map_congr_left
      intro D hD
      ext n
      simp only [Finset.mem_sdiff]
      have hdis:=hp.1 D hD
      constructor
      · rintro ⟨hnD,hnot⟩
        refine ⟨hnD,?_⟩
        intro hnF
        exact hnot ⟨hnF,fun hnC=>Finset.disjoint_left.mp hdis hnC hnD⟩
      · rintro ⟨hnD,hnot⟩
        exact ⟨hnD,fun h=>hnot h.1⟩
    rw [he] at htail
    have hC:(C\F).card+(C∩F).card=C.card := by
      rw [Finset.card_sdiff_add_card_inter]
    have hF:(F\C).card+(F∩C).card=F.card := by
      rw [Finset.card_sdiff_add_card_inter]
    rw [Finset.inter_comm F C] at hF
    simp only [List.map_cons,List.sum_cons]
    omega

/-- Remove any blocked sites, maintain at most one deletion per
block, and pay the same width bound as before blocking. -/
theorem blocked_digit_refine (C F:Finset ℕ) (L:List (Finset ℕ)) (w:ℕ→ℕ) (a b p H:ℕ)
    (hp:p.Prime) (hd:Disjoint C (L.toFinset.biUnion id)) (hL:L.Pairwise Disjoint)
    (hscale:∀ i∈C,p∣w i) (hold:attainsInterval C (fun i=>w i/p) a b)
    (hinj:∀ D∈L,Set.InjOn (fun i:ℕ=>(w i:ZMod p)) D)
    (hnz:∀ D∈L,∀ i∈D,(w i:ZMod p)≠0)
    (hsize:p+F.card≤(L.map Finset.card).sum+1)
    (hH:∀ D∈L,∀ i∈D,w i≤H) :
    attainsInterval (C∪(L.map (fun D=>D\F)).toFinset.biUnion id) w (p*a+L.length*H) (p*b) := by
  classical
  let L':=L.map (fun D=>D\F)
  have hdis:Disjoint C (L'.toFinset.biUnion id) := by
    apply hd.mono_right
    intro i hi
    obtain ⟨D,hD,hiD⟩:=Finset.mem_biUnion.mp hi
    obtain ⟨E,hE,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hD)
    exact Finset.mem_biUnion.mpr ⟨E,List.mem_toFinset.mpr hE,(Finset.mem_sdiff.mp hiD).1⟩
  have hd':L'.Pairwise Disjoint := List.pairwise_map.mpr (hL.imp (fun h=>h.mono Finset.sdiff_subset Finset.sdiff_subset))
  have hsize':p≤(L'.map Finset.card).sum+1 := by
    have h:=blocked_group_budget L F hL
    dsimp [L']
    omega
  have h1:∀ D∈L',Set.InjOn (fun i:ℕ=>(w i:ZMod p)) D := by
    intro D hD
    obtain ⟨E,hE,rfl⟩:=List.mem_map.mp hD
    exact (hinj E hE).mono Finset.sdiff_subset
  have h2:∀ D∈L',∀ i∈D,(w i:ZMod p)≠0 := by
    intro D hD
    obtain ⟨E,hE,rfl⟩:=List.mem_map.mp hD
    exact fun i hi=>hnz E hE i (Finset.mem_sdiff.mp hi).1
  have h3:∀ D∈L',∀ i∈D,w i≤H := by
    intro D hD
    obtain ⟨E,hE,rfl⟩:=List.mem_map.mp hD
    exact fun i hi=>hH E hE i (Finset.mem_sdiff.mp hi).1
  have h:=group_digit_refine C L' w a b p H hp hdis hd' hscale hold h1 h2 hsize' h3
  simpa [L',List.length_map] using h
#print axioms blocked_group_budget
#print axioms blocked_digit_refine
end Erdos287
