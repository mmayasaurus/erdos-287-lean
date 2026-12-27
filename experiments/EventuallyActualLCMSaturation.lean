import CarrierCountGrid
open Filter
open scoped BigOperators Topology
namespace Erdos287

/-- At polynomial cofactor heights, every sufficiently large maximal
prime-power layer of the raw LCM persists in the actual row mass menu,
if at least a quarter of its cofactor sites are available. -/
theorem eventually_actual_lcm_large_layers (t:ℕ) (ht:0<t) :
    ∀ᶠ k:ℕ in atTop,∀ M B:ℕ,M<2^(B+1)→B<t*(k+1)→
      ∀ p H:ℕ,0<p→p≤M→H≤p→2^k≤H→
      ∀ J:Finset ℕ,(∀ j∈J,0<j ∧ j≤H ∧ j.Coprime p)→H≤4*J.card→
      ∀ (q e:ℕ) (a:ZMod p) (r:ℚ),
        q.Prime→8≤q^e→q^e∣J.lcm id→¬q^(e+1)∣J.lcm id→
        q^e∣massDifferenceGrid (cofactorMenu J p a) r := by
  filter_upwards [eventually_general_height_targets t ht] with k h
  intro M B hM hB p H hp hpM hpH hk J hJ hN q e a r hq he hediv hmax
  have he0:0<e:=by
    by_contra! hh
    have e0:e=0:=by omega
    rw [e0,pow_zero] at he
    omega
  apply actual_lcm_grid_layer J p q e a r hp hq he0 (fun j hj=>(hJ j hj).1) hediv hmax
  apply h M B hM hB p H hp hpM hpH hk (J\maximalCarrierPool J q e)
  · intro j hj
    exact hJ j (Finset.mem_sdiff.mp hj).1
  · exact large_carrier_free_fraction J q e H hq.pos (fun j hj=>⟨(hJ j hj).1,(hJ j hj).2.1⟩) hN he

#print axioms eventually_actual_lcm_large_layers
end Erdos287
