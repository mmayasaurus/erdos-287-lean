module
public import ReserveScaleCore
@[expose] public section
namespace Erdos287
/-- At the integer level clearing by d*A converts reciprocal
weights of dilated cofactors exactly back to original weights. -/
theorem dilated_cofactor_weights (d A : Nat) (cs : List Nat) (hd : 0<d) :
    (cs.map (fun c=>d*c)).map (fun c=>(d*A)/c) = cs.map (fun c=>A/c) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro c hc
  dsimp
  exact Nat.mul_div_mul_left A c hd
#print axioms dilated_cofactor_weights
end Erdos287
