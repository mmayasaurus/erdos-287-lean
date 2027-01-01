import ChenForcedResidualFiber
import CompactPrimePole
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- A demanded set can be rejected before testing residual
choices: the required remainder's reduced denominator must
divide the LCM of the free denominator sites. -/
theorem forced_residual_den_dvd (V D B:Finset ℕ) (z:ℚ)
    (hV:∀ n∈V,0<n) (hD:D⊆B) (hB:B⊆V) (hs:∑ n∈B,(1:ℚ)/n=z):
    (z-∑ n∈D,(1:ℚ)/n).den∣(V\D).lcm id := by
  have hmem:B∈(reciprocalMassFiber V (fun n=>(1:ℚ)/n) z).filter (fun B=>D⊆B):=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB,hs⟩,hD⟩
  rw [forced_residual_fiber V D _ z (hD.trans hB)] at hmem
  obtain ⟨R,hR,_⟩:=Finset.mem_image.mp hmem
  obtain ⟨hsub,hmass⟩:=Finset.mem_filter.mp hR
  have hRV:=Finset.mem_powerset.mp hsub
  rw [←hmass]
  apply CompactPole.sum_den_dvd_common
  intro n hn
  have hv: n∈V:=(Finset.mem_sdiff.mp (hRV hn)).1
  rw [one_div,Rat.inv_natCast_den_of_pos (hV n hv)]
  exact Finset.dvd_lcm (hRV hn)

#print axioms forced_residual_den_dvd
end
end Erdos287
