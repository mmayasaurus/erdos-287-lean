import CompactPrimeTrimValuation
import CompactDyadicAnchorVal
open scoped BigOperators
namespace Erdos287.FreeLayerLift.AdaptedMenuFamily
theorem anchor_v2_cap (e:ℕ→ℕ) (h3:12∣e 3+1) (h5:12∣e 5+1):
    ∀ d∈anchorSet e,d.factorization 2≤2 := by
  intro d hd
  by_cases h:d=0
  · simp [h]
  · by_contra! hf
    have hh:2^3∣d:=(Nat.Prime.pow_dvd_iff_le_factorization (by decide:Nat.Prime 2) h).mpr (by omega)
    exact anchor_not_eight e h3 h5 d hd hh
#print axioms anchor_v2_cap
end Erdos287.FreeLayerLift.AdaptedMenuFamily
