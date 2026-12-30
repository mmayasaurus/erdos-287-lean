import CompactSparsePeriodAlign
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
open scoped BigOperators
namespace Erdos287.FreeLayerLift
theorem anchor_period_lcm (P:Finset ℕ) (hP:∀ p∈P,3≤p):
    0<12*(P.lcm (fun p=>p-1)) ∧
    (∀ p∈P,p-1∣12*(P.lcm (fun p=>p-1))) ∧
    12*(P.lcm (fun p=>p-1))≤12*(∏ p∈P,(p-1)) := by
  have hpos:0<P.lcm (fun p=>p-1):=Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun p hp=>by have :=hP p hp;omega))
  refine ⟨by omega,fun p hp=>dvd_mul_of_dvd_right (Finset.dvd_lcm (f:=fun q:ℕ=>q-1) hp) 12,?_⟩
  exact Nat.mul_le_mul_left 12 (Nat.le_of_dvd (Finset.prod_pos (fun p hp=>by have :=hP p hp;omega)) (P.lcm_dvd_prod _))
#print axioms anchor_period_lcm
end Erdos287.FreeLayerLift
