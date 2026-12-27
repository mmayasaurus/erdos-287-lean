import GridConditionedCover
open scoped BigOperators
namespace Erdos287

/-- A single fractional coordinate necessarily has denominator
dividing every integer test coefficient at that coordinate. -/
theorem single_site_integer_test (x:ℚ) (w:ℕ) (a z:ℤ)
    (h:(a:ℚ)+(w:ℚ)*x=z):x.den∣w:=by
  by_cases hw:w=0
  · simp [hw]
  have hwq:(w:ℚ)≠0:=by exact_mod_cast hw
  have he:x=((z-a:ℤ):ℚ)/(w:ℚ):=by
    apply (eq_div_iff hwq).mpr
    push_cast
    linarith
  have he':x=Rat.divInt (z-a) (w:ℤ):=by
    rw [Rat.divInt_eq_div]
    push_cast
    simpa using he
  rw [he']
  exact Int.natCast_dvd.mp (Rat.den_dvd (z-a) (w:ℤ))

/-- If integer tests at the remaining fractional site have coprime
coefficients, they force it to be a genuine Boolean choice. -/
theorem single_site_coprime_tests (x:ℚ) (u v:ℕ) (a b z w:ℤ)
    (h1:(a:ℚ)+(u:ℚ)*x=z) (h2:(b:ℚ)+(v:ℚ)*x=w)
    (hc:Nat.Coprime u v) (hx:0≤x∧x≤1):x=0∨x=1:=by
  have hd:=Nat.dvd_gcd (single_site_integer_test x u a z h1) (single_site_integer_test x v b w h2)
  rw [hc.gcd_eq_one] at hd
  have hden:=Nat.dvd_one.mp hd
  have he:x=(x.num:ℚ):=by rw [←Rat.num_div_den x,hden];norm_num
  rw [he] at hx
  have h0:0≤x.num:=by exact_mod_cast hx.1
  have h1':x.num≤1:=by exact_mod_cast hx.2
  rcases (show x.num=0∨x.num=1 by omega) with hh|hh
  · left; rw [he,hh];norm_num
  · right; rw [he,hh];norm_num
#print axioms single_site_integer_test
#print axioms single_site_coprime_tests
end Erdos287
