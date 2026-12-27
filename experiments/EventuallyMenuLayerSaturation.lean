import ModularMenuSaturation
import EventuallyGeneralHeightCoverage
open Filter
open scoped Topology BigOperators
namespace Erdos287

/-- For polynomial-height rows at sufficiently large scales, a
large free complement automatically realizes the residues needed
to retain any uniquely active maximal layer. -/
theorem eventually_modular_menu_layers (t:ℕ) (ht:0<t) :
    ∀ᶠ k:ℕ in atTop,∀ M B:ℕ,M<2^(B+1)→B<t*(k+1)→
      ∀ p H:ℕ,0<p→p≤M→H≤p→2^k≤H→
      ∀ J U:Finset ℕ,U⊆J→(∀ j∈J\U,0<j ∧ j≤H ∧ j.Coprime p)→
      H≤8*(J\U).card→
      ∀ (q e C j:ℕ) (v:ℕ→ℤ) (a:ZMod p),
        j∈U→0<C→q.Prime→q^e∣C→¬(q:ℤ)∣v j→
        (∀ l∈J\U,(q:ℤ)∣v l) →
        ∃ A⊆J,∃ T⊆J,
          (∑ l∈A,(l:ZMod p)⁻¹)=a ∧ (∑ l∈T,(l:ZMod p)⁻¹)=a ∧
          q^e∣((((∑ l∈A,v l)-(∑ l∈T,v l):ℤ):ℚ)/(C:ℚ)).den := by
  filter_upwards [eventually_general_height_targets t ht] with k h
  intro M B hM hB p H hp hpM hpH hk J U hU hJ hN q e C j v a hj hC hq hpow hv hout
  have hc:=h M B hM hB p H hp hpM hpH hk (J\U) hJ hN
  exact modular_menu_retains_layer J U p q e C (fun l=>(l:ZMod p)⁻¹) v a j hU hj hC hq hpow hv hout hc

#print axioms eventually_modular_menu_layers
end Erdos287
