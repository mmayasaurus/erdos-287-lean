import MaximalLCMCarrier
import ActualEventualCofactorLayer
open Filter
open scoped BigOperators Topology
namespace Erdos287

def maximalCarrierPool (J:Finset ℕ) (q e:ℕ) := J.filter (fun j=>q^e∣j)

theorem actual_lcm_grid_layer (J:Finset ℕ) (p q e:ℕ) (a:ZMod p) (r:ℚ)
    (hp:0<p) (hq:q.Prime) (he0:0<e) (hpos:∀ j∈J,0<j)
    (he:q^e∣J.lcm id) (hmax:¬q^(e+1)∣J.lcm id)
    (hc:∀ b:ZMod p,∃ A⊆J\maximalCarrierPool J q e,∑ j∈A,(j:ZMod p)⁻¹=b):
    q^e∣massDifferenceGrid (cofactorMenu J p a) r := by
  have hC:0<J.lcm id:=by
    apply Nat.pos_of_ne_zero
    simp only [ne_eq,Finset.lcm_eq_zero_iff]
    push_neg
    exact fun n hn=>(hpos n hn).ne'
  obtain ⟨j,hj,hjd,hunit⟩:=maximal_lcm_cleared_unit J q e hq hpos he hmax he0
  exact actual_cofactor_grid_lower J p q e (J.lcm id) j (maximalCarrierPool J q e) a r
    (Finset.filter_subset _ _) (Finset.mem_filter.mpr ⟨hj,hjd⟩) hp hC hq he
    (fun j hj=>⟨hpos j hj,Finset.dvd_lcm hj⟩) hunit
    (fun j hj=>noncarrier_cleared_divisible J q e j hq hpos he (Finset.mem_sdiff.mp hj).1
      (fun hd=>(Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1,hd⟩))) hc
#print axioms actual_lcm_grid_layer
end Erdos287
