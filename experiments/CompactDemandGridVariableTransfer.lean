import CompactDemandGridVariableExact
import CompactDemandGridCountTransfer
open scoped BigOperators Pointwise
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def variableCountCentre (p E:ℕ) (D:Finset ℕ) (w L:Finset ℕ→ℕ) (U:Finset ℕ):ZMod p :=
  (E:ZMod p)*(w U:ZMod p)+(L U:ZMod p)

def variableCountLengths (p E:ℕ) (D:Finset ℕ) (w L M:Finset ℕ→ℕ)
    (A:Finset (Finset ℕ)) (a:ZMod p):ℕ :=
  (A.filter (fun U=>variableCountCentre p E D w L U=a)).sup M

theorem variable_count_demand_rank (p E k:ℕ) [Fact p.Prime]
    (R D F:Finset ℕ) (A:Finset (Finset ℕ)) (w:ℕ→ℕ) (L M:Finset ℕ→ℕ)
    (hE:0<E) (hEp:E<p) (hM:∀ U∈A,M U≤p)
    (hFR:F⊆R\D)
    (hF:∀ x∈F,0<x ∧ x∣E ∧ (w x:ZMod p)=(x:ZMod p)⁻¹)
    (hA:∀ U∈A,U⊆R\D ∧ Disjoint U F ∧ D.card+U.card≤k)
    (hGrid:∀ U∈A,∀ j<M U,∃ V⊆F,V.card=k-D.card-U.card ∧ gridNumerator E V=L U+j):
    let W:=fun U:Finset ℕ=>(∑ x∈D,w x)+(∑ x∈U,w x)
    let C:=A.image (variableCountCentre p E D W L)
    let ell:=variableCountLengths p E D W L M A
    (∑ a∈C,circularVariableLength p C ell a)≤
      (fixedCountDemandResidues R D w p k).card := by
  classical
  dsimp only
  let W:=fun U:Finset ℕ=>(∑ x∈D,w x)+(∑ x∈U,w x)
  let C:=A.image (variableCountCentre p E D W L)
  let ell:=variableCountLengths p E D W L M A
  change (∑ a∈C,circularVariableLength p C ell a)≤_
  have hEll:∀ a∈C,ell a≤p:=by
    intro a ha
    exact Finset.sup_le (fun U hU=>hM U (Finset.mem_filter.mp hU).1)
  rw [←variable_blocks_exact p C ell hEll]
  let S:=(fixedCountDemandResidues R D w p k).image (fun r:ℕ=>(E:ZMod p)*(r:ZMod p))
  have hEn:(E:ZMod p)≠0:=by
    intro h
    have :=Nat.le_of_dvd hE ((ZMod.natCast_eq_zero_iff E p).mp h)
    omega
  have hs:C.biUnion (fun a=>circularForwardBlock p a (ell a))⊆S:=by
    intro z hz
    obtain ⟨a,ha,hz⟩:=Finset.mem_biUnion.mp hz
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨U₀,hU₀,he₀⟩:=Finset.mem_image.mp ha
    let P:=A.filter (fun U=>variableCountCentre p E D W L U=a)
    have hP:P.Nonempty:=⟨U₀,Finset.mem_filter.mpr ⟨hU₀,he₀⟩⟩
    obtain ⟨U,hU,hmax⟩:=Finset.exists_max_image P M hP
    have hU' := Finset.mem_filter.mp hU
    have hreach:ell a≤M U:=Finset.sup_le (fun V hV=>hmax V hV)
    have hjM:j<M U:=(Finset.mem_range.mp hj).trans_le hreach
    obtain ⟨V,hVF,hcard,hnum⟩:=hGrid U hU'.1 j hjM
    obtain ⟨hUR,hUdis,hUk⟩:=hA U hU'.1
    have hVdis:Disjoint U V:=hUdis.mono_right hVF
    have hUV:U∪V⊆R\D:=Finset.union_subset hUR (hVF.trans hFR)
    have hUVcard:D.card+(U∪V).card=k:=by
      rw [Finset.card_union_of_disjoint hVdis]
      omega
    have hv:=grid_inverse_sum p E V w hE hEp (fun x hx=>hF x (hVF hx))
    refine Finset.mem_image.mpr ⟨((∑ x∈D,w x)+(∑ x∈U∪V,w x))%p,?_,?_⟩
    · exact Finset.mem_image.mpr ⟨U∪V,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hUV,hUVcard⟩,rfl⟩
    · rw [←hU'.2,ZMod.natCast_mod,Finset.sum_union hVdis]
      dsimp [variableCountCentre,W]
      push_cast at hv ⊢
      rw [hv,hnum]
      push_cast
      field_simp
      ring
  exact (Finset.card_le_card hs).trans Finset.card_image_le

#print axioms variable_count_demand_rank
end Erdos287
