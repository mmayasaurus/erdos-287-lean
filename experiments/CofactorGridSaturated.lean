import ActualCofactorLayerSaturation
open scoped BigOperators
namespace Erdos287

def cofactorMenu (J:Finset ℕ) (p:ℕ) (a:ZMod p) : Finset ℚ :=
  ((J.powerset).filter (fun A:Finset ℕ=>∑ l∈A,(l:ZMod p)⁻¹=a)).image
    (fun A:Finset ℕ=>∑ l∈A,(1:ℚ)/(p*l:ℕ))

theorem actual_cofactor_grid_lower (J:Finset ℕ) (p q e C j:ℕ) (U:Finset ℕ)
    (a:ZMod p) (r:ℚ)
    (hU:U⊆J) (hj:j∈U) (hp:0<p) (hC:0<C) (hq:q.Prime) (hpow:q^e∣C)
    (hJ:∀ l∈J,0<l ∧ l∣C) (hv:¬q∣C/j) (hout:∀ l∈J\U,q∣C/l)
    (hcover:∀ b:ZMod p,∃ B⊆J\U,∑ l∈B,(l:ZMod p)⁻¹=b) :
    q^e∣massDifferenceGrid (cofactorMenu J p a) r := by
  obtain ⟨A,hA,B,hB,hAs,hBs,hd⟩:=actual_cofactor_layer_persists J U p q e C j
    hU hj hp hC hq hpow hJ hv hout a hcover
  have hmA:(∑ l∈A,(1:ℚ)/(p*l:ℕ))∈cofactorMenu J p a:=
    Finset.mem_image.mpr ⟨A,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA,hAs⟩,rfl⟩
  have hmB:(∑ l∈B,(1:ℚ)/(p*l:ℕ))∈cofactorMenu J p a:=
    Finset.mem_image.mpr ⟨B,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB,hBs⟩,rfl⟩
  exact hd.trans (mass_grid_contains_difference _ r _ _ hmA hmB)

#print axioms actual_cofactor_grid_lower
end Erdos287
