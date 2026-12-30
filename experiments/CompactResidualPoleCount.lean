import CompactResidualLargePrime
import CompactPrimePole
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

/-- Any prime remaining in a reduced reciprocal denominator must occur
in at least one selected physical denominator, so it cannot be above B. -/
theorem residual_prime_has_carrier (B p:ℕ) (S:Finset ℕ) (hS:S⊆Finset.Icc 2 B)
    (hp:p.Prime) (hd:p∣(bandMass S).den):
    ∃ d∈S,p∣d := by
  classical
  by_contra! hn
  have hD:∀ d∈S,¬p∣d:=hn
  have hsub:∀ d∈S,p^(Nat.log p B)∣evenD B/d:=by
    intro d hd'
    have hpd:p^(Nat.log p B)∣evenD B:=(hp.pow_dvd_iff_le_factorization (evenD_pos B).ne').mpr (by rw [evenD_log_val B p hp])
    have hdd:d∣evenD B:=Finset.dvd_lcm (hS hd')
    have hmul:=Nat.mul_div_cancel' hdd
    have hcop:Nat.Coprime (p^(Nat.log p B)) d:=(hp.coprime_iff_not_dvd.mpr (hD d hd')).pow_left _
    rw [←hmul] at hpd
    exact hcop.dvd_of_dvd_mul_left hpd
  have hsum:(p:ℤ)^(Nat.log p B)∣∑ d∈S,((evenD B/d:ℕ):ℤ):=by
    apply Finset.dvd_sum
    intro d hd'
    exact_mod_cast hsub d hd'
  exact (bandMass_den_clear B p S hS hp hsum) hd
#print axioms residual_prime_has_carrier
end Erdos287.FreeLayerLift
