import CofactorGridSaturated
open Filter
open scoped BigOperators Topology
namespace Erdos287

/-- At sufficiently large polynomial cofactor heights, mass-grid
layer persistence follows for actual reciprocal row menus whenever
a positive fraction of the cofactors remains free off a maximal layer. -/
theorem eventually_actual_cofactor_grid_layers (t:ℕ) (ht:0<t) :
    ∀ᶠ k:ℕ in atTop,∀ M B:ℕ,M<2^(B+1)→B<t*(k+1)→
      ∀ p H:ℕ,0<p→p≤M→H≤p→2^k≤H→
      ∀ J U:Finset ℕ,U⊆J→(∀ j∈J\U,0<j ∧ j≤H ∧ j.Coprime p)→
      H≤8*(J\U).card→
      ∀ (q e C j:ℕ) (a:ZMod p) (r:ℚ),
        j∈U→0<C→q.Prime→q^e∣C→
        (∀ l∈J,0<l ∧ l∣C)→¬q∣C/j→(∀ l∈J\U,q∣C/l)→
        q^e∣massDifferenceGrid (cofactorMenu J p a) r := by
  filter_upwards [eventually_general_height_targets t ht] with k h
  intro M B hM hB p H hp hpM hpH hk J U hU hJ hN q e C j a r hj hC hq hpow hJdiv hv hout
  exact actual_cofactor_grid_lower J p q e C j U a r hU hj hp hC hq hpow hJdiv hv hout
    (h M B hM hB p H hp hpM hpH hk (J\U) hJ hN)

#print axioms eventually_actual_cofactor_grid_layers
end Erdos287
