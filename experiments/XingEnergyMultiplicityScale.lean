import XingEnergyScaleParameters
open Filter
open scoped Topology
namespace Erdos287
set_option maxHeartbeats 500000

/-- Any constant is absorbed by the dyadic exponent surplus. Keeping
it symbolic avoids evaluating an astronomically large divisor constant. -/
theorem xing_energy_multiplicity_scale (C k:ℕ) (hk:64≤k) :
    ∀ᶠ h:ℕ in atTop, C*2^(3*h)≤(2^(h/16))^k := by
  let j:=Nat.log 2 C+1
  have hC:C≤2^j:= (Nat.lt_pow_succ_log_self (by decide) C).le
  filter_upwards [eventually_ge_atTop (j+64)] with h hh
  rw [←pow_mul]
  calc
    _≤2^j*2^(3*h):=Nat.mul_le_mul_right _ hC
    _=2^(j+3*h):=(pow_add ..).symm
    _≤2^(h/16*64):=Nat.pow_le_pow_right (by decide) (by omega)
    _≤_:=Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hk)

#print axioms xing_energy_multiplicity_scale
end Erdos287
