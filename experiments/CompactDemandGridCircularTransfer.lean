import CompactDemandGridCircularFormula
import CompactDemandGridProductTransfer
open scoped BigOperators Pointwise
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def scaledReflectedCentres (p E L:ℕ) (R D F:Finset ℕ)
    (w:ℕ→ℕ) (T:ℕ→Finset ℕ):Finset (ZMod p):=
  (witnessAnchors p D F w T ∪
      (witnessAnchors p D F w T).image (fun a=>(demandCentre R D w:ZMod p)-
        ((∑ x∈F,w x:ℕ):ZMod p)-a)).image
    (fun z=>(E:ZMod p)*z+(L:ZMod p))

theorem circular_grid_demand_rank (p E L M:ℕ) [Fact p.Prime]
    (R D F:Finset ℕ) (w:ℕ→ℕ) (T:ℕ→Finset ℕ)
    (hE:0<E) (hEp:E<p) (hM:M≤p)
    (hD:D⊆R) (hT:∀ d∈D,T d⊆R\D) (hFR:F⊆R\D)
    (hF:∀ x∈F,0<x ∧ x∣E ∧ (w x:ZMod p)=(x:ZMod p)⁻¹)
    (hGrid:∀ j<M,L+j∈gridSubsetNumerators E F):
    (∑ a∈scaledReflectedCentres p E L R D F w T,
      circularTruncatedGap p (scaledReflectedCentres p E L R D F w T) M a)≤
        (shiftedDemandResidues R D w p).card := by
  classical
  rw [←circular_gap_formula p _ M hM]
  let A:=witnessAnchors p D F w T ∪
      (witnessAnchors p D F w T).image (fun a=>(demandCentre R D w:ZMod p)-
        ((∑ x∈F,w x:ℕ):ZMod p)-a)
  let S:=(shiftedDemandResidues R D w p).image (fun r:ℕ=>(E:ZMod p)*(r:ZMod p))
  have hEn:(E:ZMod p)≠0:=by
    intro h
    have :=Nat.le_of_dvd hE ((ZMod.natCast_eq_zero_iff E p).mp h)
    omega
  have hs:scaledReflectedCentres p E L R D F w T+
      (Finset.range M).image (fun j:ℕ=>(j:ZMod p))⊆S:=by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp hz
    obtain ⟨c,hc,rfl⟩:=Finset.mem_image.mp ha
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hb
    obtain ⟨U,hU,hnum⟩:=Finset.mem_image.mp (hGrid j (Finset.mem_range.mp hj))
    have hUF:U⊆F:=Finset.mem_powerset.mp hU
    have hu:=grid_inverse_sum p E U w hE hEp (fun x hx=>hF x (hUF hx))
    have hb':((∑ x∈U,w x:ℕ):ZMod p)∈subsetWeights p F w:=Finset.mem_image.mpr ⟨U,hU,rfl⟩
    have hc':c∈A:=hc
    have hm:=demand_anchor_reflection_subset p R D F w T hD hT hFR
      (Finset.mem_add.mpr ⟨c,hc',_,hb',rfl⟩)
    obtain ⟨r,hr,heq⟩:=Finset.mem_image.mp hm
    refine Finset.mem_image.mpr ⟨r,hr,?_⟩
    rw [heq, mul_add,hu,hnum]
    push_cast
    field_simp
    ring
  exact (Finset.card_le_card hs).trans Finset.card_image_le

#print axioms circular_grid_demand_rank
end Erdos287
