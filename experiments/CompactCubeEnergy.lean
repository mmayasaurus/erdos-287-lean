import CompactDistinctEnergy
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

/-- A cubic size threshold for arbitrary distinct nonzero inverse residues. -/
theorem inverse_full_cube (p:ℕ) [Fact p.Prime] (J:Finset ℕ)
    (hJ:∀ j∈J,0<j∧j<p) (h16:16≤J.card)
    (hlog:2*Real.log (2*(p:ℝ))≤(J.card:ℝ))
    (hcube:512*Real.log (2*(p:ℝ))*(p:ℝ)^2≤(J.card:ℝ)^3):
    ∀ r:ZMod p,∃ S⊆J,(∑ j∈S,(j:ZMod p)⁻¹)=r := by
  let U:=J.card/8
  have hU1:8*U≤J.card:=by
    dsimp [U]
    omega
  have hU2:J.card≤16*U:=by
    dsimp [U]
    omega
  have hlarge:2*(2*U+1)<J.card:=by omega
  have hUR:(J.card:ℝ)≤16*(U:ℝ):=by exact_mod_cast hU2
  have hsq:(J.card:ℝ)^2≤256*(U:ℝ)^2:=by
    nlinarith [mul_nonneg (sub_nonneg.mpr hUR) (show 0≤16*(U:ℝ)+(J.card:ℝ) by positivity)]
  have hh:=mul_le_mul_of_nonneg_right hsq (show (0:ℝ)≤J.card by positivity)
  have henergy:2*Real.log (2*(p:ℝ))*(p:ℝ)^2≤(U:ℝ)^2*J.card:=by
    nlinarith only [hcube,hh]
  intro r
  by_contra! hmiss
  have h:=inverse_missing_target_card p J U r hJ hlog henergy hmiss
  omega

#print axioms inverse_full_cube
end Erdos287.FreeLayerLift
