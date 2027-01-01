import XingIntervalEnergy
open scoped BigOperators
namespace Erdos287

/-- An explicit surplus of carrier pairs over deletions forces a positive
energy lower bound, in normalized rational rather than integer units. -/
theorem xing_energy_lower (A K R D H T:ℕ) (E:ℚ)
    (hR:0<R) (hH:0<H)
    (hbound:(A:ℚ)*K≤R*(D+(H:ℚ)^2*E))
    (hsurplus:R*(D+H^2*T)≤A*K):
    (T:ℚ)≤E := by
  have hsurplus' : (R:ℚ)*(D+(H:ℚ)^2*T)≤(A:ℚ)*K := by
    exact_mod_cast hsurplus
  have he:=hsurplus'.trans hbound
  have hR':0<(R:ℚ):=by exact_mod_cast hR
  have hH':0<(H:ℚ)^2:=by positivity
  have h1:=le_of_mul_le_mul_left he hR'
  have h2 : (H:ℚ)^2*(T:ℚ)≤(H:ℚ)^2*E:=by linarith
  exact le_of_mul_le_mul_left h2 hH'

#print axioms xing_energy_lower
end Erdos287
