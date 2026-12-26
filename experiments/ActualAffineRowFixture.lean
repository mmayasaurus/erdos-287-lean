import AffineCutFixture
import CofactorGridTransfer
import IndependentGapGeometry
open scoped BigOperators
namespace Erdos287
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def row31Menu : Finset ℕ := ((Finset.Icc 4 10).powerset.filter
    (fun S=>(∑ j∈S,2520/j)%31=0)).image (fun S=>(∑ j∈S,2520/j)/31)
def row37Menu : Finset ℕ := ((Finset.Icc 6 11).powerset.filter
    (fun S=>(∑ j∈S,27720/j)%37=0)).image (fun S=>(∑ j∈S,27720/j)/185)

theorem actual_affine_menus : row31Menu={0,36,42,49} ∧ row37Menu={0,49,60} := by
  decide +kernel

/-- Independent interval estimates and the overall denominator
    check survive, but the exact affine congruence rejects. -/
theorem actual_affine_no_target (x y:ℚ)
    (hx:x.den∣2520) (hy:y.den∣5544)
    (hX:x≤49/2520) (hY:y≤60/5544) :
    x+y≠811/27720 := by
  intro hs
  have h := affine_cut_congruence 504 5 11 x (811/27720) 811
    (by decide) (by decide) (by decide)
    (by norm_num; exact hx) (by rw [show (811:ℚ)/27720-x=y by linarith]; norm_num; exact hy)
    (by norm_num)
  obtain ⟨t,ht,⟨z,hz⟩⟩ := h
  norm_num at ht hz
  have hlo : (511:ℚ)/27720≤x := by linarith
  have htlo : (47:ℤ)≤t := by
    have h : (511:ℚ)/27720≤(t:ℚ)/2520 := by rwa [←ht]
    have hh := (div_le_div_iff₀ (by norm_num) (by norm_num)).mp h
    have hh' : (511:ℤ)*2520≤t*27720 := by exact_mod_cast hh
    omega
  have hthi : t≤49 := by
    have h : (t:ℚ)/2520≤49/2520 := by rwa [←ht]
    have h' := (div_le_div_iff_of_pos_right (by norm_num)).mp h
    exact_mod_cast h'
  omega

/-- Both independent envelopes contain actual menu endpoints and
    the target denominator divides the joint LCM. -/
theorem actual_affine_envelopes_pass :
    (539:ℕ)∈row31Menu.image (fun t=>11*t) ∧
    (300:ℕ)∈row37Menu.image (fun t=>5*t) ∧
    511≤539 ∧ 272≤300 ∧ 811≤539+300 ∧
    (811:ℕ).Coprime 27720 ∧ Nat.lcm 2520 5544=27720 := by
  rw [actual_affine_menus.1,actual_affine_menus.2]
  decide

def row31Sites := (Finset.Icc 4 10).image (fun j=>31*j)
def row37Sites := (Finset.Icc 6 11).image (fun j=>37*j)

theorem actual_affine_geometry :
    Disjoint row31Sites row37Sites ∧
    (∀ n∈row31Sites∪row37Sites,n+1∉row31Sites∪row37Sites) ∧
    (∀ n∈row31Sites∪row37Sites,123<n ∧ n<408) := by
  decide +kernel

theorem actual_affine_all_masks (A B:Finset ℕ) (hA:A⊆row31Sites) (hB:B⊆row37Sites) :
    gapSafe ((Finset.Icc 123 408)\(A∪B)) 123 408 := by
  have hsub := Finset.union_subset_union hA hB
  have hgeom := actual_affine_geometry
  refine ⟨?_,?_,?_⟩
  · exact Finset.mem_sdiff.mpr ⟨by decide,fun h=>by have := hgeom.2.2 _ (hsub h);omega⟩
  · exact Finset.mem_sdiff.mpr ⟨by decide,fun h=>by have := hgeom.2.2 _ (hsub h);omega⟩
  · intro n ha hb
    by_cases hn:n∈A∪B
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
        fun h=>hgeom.2.1 n (hsub hn) (hsub h)⟩)
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨ha,hb.le⟩,hn⟩)

#print axioms actual_affine_menus
#print axioms actual_affine_no_target
#print axioms actual_affine_envelopes_pass
#print axioms actual_affine_geometry
#print axioms actual_affine_all_masks
end Erdos287
