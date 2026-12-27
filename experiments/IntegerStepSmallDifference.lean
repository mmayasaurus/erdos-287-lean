import IntrinsicIntegerLattice
open scoped BigOperators
namespace Erdos287

/-- The gcd of differences divides every pairwise difference, even
if neither value is the reference. -/
theorem int_step_pair_difference (m:Finset ℤ) (r x y:ℤ) (hx:x∈m) (hy:y∈m):
    (integerDifferenceStep m r:ℤ)∣x-y := by
  have h:=dvd_sub (int_step_difference_dvd m r x hx) (int_step_difference_dvd m r y hy)
  have he:(x-r)-(y-r)=x-y:=by ring
  rwa [he] at h

theorem int_step_prime_avoidance (m:Finset ℤ) (r x y:ℤ) (q:ℕ)
    (hx:x∈m) (hy:y∈m) (hn:¬(q:ℤ)∣x-y) :
    ¬q∣integerDifferenceStep m r := by
  intro h
  exact hn ((Int.natCast_dvd_natCast.mpr h).trans (int_step_pair_difference m r x y hx hy))

/-- A short signed rational difference N/D bounds a numerator gcd
coprime to the clearing denominator C, even when C is huge. -/
theorem int_step_small_rational_difference (m:Finset ℤ) (r x y N:ℤ) (C D:ℕ)
    (hx:x∈m) (hy:y∈m) (hC:0<C) (hD:0<D)
    (he:(x-y:ℚ)/(C:ℚ)=(N:ℚ)/(D:ℚ))
    (hc:(integerDifferenceStep m r).Coprime C) :
    integerDifferenceStep m r∣N.natAbs := by
  have hxy:(x-y:ℤ)*(D:ℤ)=N*(C:ℤ):=by
    exact_mod_cast (div_eq_div_iff (by positivity : (C:ℚ)≠0) (by positivity : (D:ℚ)≠0)).mp he
  have hl:(integerDifferenceStep m r:ℤ)∣N*(C:ℤ):=by
    rw [←hxy]
    exact dvd_mul_of_dvd_left (int_step_pair_difference m r x y hx hy) _
  have hnat:integerDifferenceStep m r∣N.natAbs*C:=by
    have hh:=Int.natCast_dvd.mp hl
    simpa [Int.natAbs_mul] using hh
  exact hc.dvd_of_dvd_mul_right hnat

theorem int_step_small_bound (m:Finset ℤ) (r x y N:ℤ) (C D:ℕ)
    (hx:x∈m) (hy:y∈m) (hC:0<C) (hD:0<D)
    (he:(x-y:ℚ)/(C:ℚ)=(N:ℚ)/(D:ℚ)) (hn:N≠0)
    (hc:(integerDifferenceStep m r).Coprime C) :
    integerDifferenceStep m r≤N.natAbs := by
  apply Nat.le_of_dvd (Int.natAbs_pos.mpr hn)
  exact int_step_small_rational_difference m r x y N C D hx hy hC hD he hc

#print axioms int_step_pair_difference
#print axioms int_step_prime_avoidance
#print axioms int_step_small_bound
end Erdos287
