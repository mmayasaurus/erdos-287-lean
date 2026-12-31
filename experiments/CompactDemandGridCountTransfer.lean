import CompactDemandGridCountBits
open scoped BigOperators Pointwise
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def fixedCountDemandResidues (R D:Finset ℕ) (w:ℕ→ℕ) (p k:ℕ):Finset ℕ :=
  ((R\D).powerset.filter (fun U=>D.card+U.card=k)).image
    (fun U=>((∑ x∈D,w x)+(∑ x∈U,w x))%p)

def countGridCentres (p E L:ℕ) (D F:Finset ℕ)
    (A:Finset (Finset ℕ)) (w:ℕ→ℕ):Finset (ZMod p):=
  A.image (fun U=>(E:ZMod p)*(((∑ x∈D,w x)+(∑ x∈U,w x):ℕ):ZMod p)+(L:ZMod p))

theorem count_grid_demand_rank (p E L M k:ℕ) [Fact p.Prime]
    (R D F:Finset ℕ) (A:Finset (Finset ℕ)) (w:ℕ→ℕ)
    (hE:0<E) (hEp:E<p) (hM:M≤p)
    (hFR:F⊆R\D)
    (hF:∀ x∈F,0<x ∧ x∣E ∧ (w x:ZMod p)=(x:ZMod p)⁻¹)
    (hA:∀ U∈A,U⊆R\D ∧ Disjoint U F ∧ D.card+U.card≤k)
    (hGrid:∀ U∈A,∀ j<M,∃ V⊆F,V.card=k-D.card-U.card ∧ gridNumerator E V=L+j):
    (∑ a∈countGridCentres p E L D F A w,
      circularTruncatedGap p (countGridCentres p E L D F A w) M a)≤
        (fixedCountDemandResidues R D w p k).card := by
  classical
  rw [←circular_gap_formula p _ M hM]
  let S:=(fixedCountDemandResidues R D w p k).image (fun r:ℕ=>(E:ZMod p)*(r:ZMod p))
  have hEn:(E:ZMod p)≠0:=by
    intro h
    have :=Nat.le_of_dvd hE ((ZMod.natCast_eq_zero_iff E p).mp h)
    omega
  have hs:countGridCentres p E L D F A w+
      (Finset.range M).image (fun j:ℕ=>(j:ZMod p))⊆S:=by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp hz
    obtain ⟨U,hU,rfl⟩:=Finset.mem_image.mp ha
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hb
    obtain ⟨V,hVF,hcard,hnum⟩:=hGrid U hU j (Finset.mem_range.mp hj)
    obtain ⟨hUR,hUdis,hUk⟩:=hA U hU
    have hVdis:Disjoint U V:=hUdis.mono_right hVF
    have hW:U∪V⊆R\D:=Finset.union_subset hUR (hVF.trans hFR)
    have hWcard:D.card+(U∪V).card=k:=by
      rw [Finset.card_union_of_disjoint hVdis]
      omega
    have hv:=grid_inverse_sum p E V w hE hEp (fun x hx=>hF x (hVF hx))
    refine Finset.mem_image.mpr ⟨((∑ x∈D,w x)+(∑ x∈U∪V,w x))%p,?_,?_⟩
    · exact Finset.mem_image.mpr ⟨U∪V,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hW,hWcard⟩,rfl⟩
    · rw [ZMod.natCast_mod,Finset.sum_union hVdis]
      push_cast
      push_cast at hv
      rw [hv,hnum]
      push_cast
      field_simp
      ring
  exact (Finset.card_le_card hs).trans Finset.card_image_le

#print axioms count_grid_demand_rank
end Erdos287
