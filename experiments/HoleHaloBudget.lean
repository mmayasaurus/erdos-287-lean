import RestoreLowSites
open scoped BigOperators
namespace Erdos287
def holeHalo (H:Finset ℕ):Finset ℕ:=H∪H.image (fun x=>x-1)∪H.image (fun x=>x+1)

theorem hole_halo_card (H:Finset ℕ):(holeHalo H).card≤3*H.card:=by
  have h1:=Finset.card_union_le H (H.image (fun x=>x-1))
  have h2:=Finset.card_union_le (H∪H.image (fun x=>x-1)) (H.image (fun x=>x+1))
  have h3:(H.image (fun x=>x-1)).card≤H.card:=Finset.card_image_le
  have h4:(H.image (fun x=>x+1)).card≤H.card:=Finset.card_image_le
  dsimp [holeHalo]
  omega

theorem site_outside_hole_halo_safe (A P:Finset ℕ) (a M d:ℕ)
    (hd:a<d∧d<M) (hP:d∈P)
    (havoid:d∉holeHalo (Finset.Icc a M\A)):
    d∈safeEvenReserve P A a M := by
  classical
  let H:=Finset.Icc a M\A
  have hmem(x:ℕ)(hI:x∈Finset.Icc a M)(h:x∉H):x∈A:=by
    by_contra! ha
    exact h (Finset.mem_sdiff.mpr ⟨hI,ha⟩)
  have h0:d∉H:=fun h=>havoid (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have h1:d-1∉H:=by
    intro h
    have he:d=(d-1)+1:=by omega
    exact havoid (Finset.mem_union_right _ (he ▸ Finset.mem_image_of_mem (fun x=>x+1) h))
  have h2:d+1∉H:=by
    intro h
    have he:d=(d+1)-1:=by omega
    exact havoid (Finset.mem_union_left _ (Finset.mem_union_right _ (he ▸ Finset.mem_image_of_mem (fun x=>x-1) h)))
  exact Finset.mem_filter.mpr ⟨hP,hd.1,hd.2,
    hmem d (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) h0,
    hmem (d-1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) h1,
    hmem (d+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) h2⟩
#print axioms hole_halo_card
#print axioms site_outside_hole_halo_safe
end Erdos287
