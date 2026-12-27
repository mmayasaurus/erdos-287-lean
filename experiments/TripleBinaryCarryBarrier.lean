import TwoSiteActualCarry
open scoped BigOperators
namespace Erdos287

/-- Three distinct positive reciprocal weights can have a nontrivial
common dyadic lattice fractional solution. This local example uses
denominators 4,6,12 with clearing denominator 12. -/
theorem three_site_all_binary_quotients :
    ∀ k:ℕ,carryInteger (((3/2^k:ℕ):ℚ)/2+((2/2^k:ℕ):ℚ)/2+((1/2^k:ℕ):ℚ)/2):=by
  intro k
  by_cases hk:k<2
  · interval_cases k
    · exact ⟨3,by norm_num⟩
    · exact ⟨1,by norm_num⟩
  · have hpow:4≤2^k:=by
      calc
        4=2^2:=by decide
        _≤2^k:=Nat.pow_le_pow_right (by decide) (by omega)
    have h3:3/2^k=0:=Nat.div_eq_of_lt (by omega)
    have h2:2/2^k=0:=Nat.div_eq_of_lt (by omega)
    have h1:1/2^k=0:=Nat.div_eq_of_lt (by omega)
    exact ⟨0,by simp [h3,h2,h1]⟩

theorem three_site_fractional_mass : (1/2:ℚ)/4+(1/2:ℚ)/6+(1/2:ℚ)/12=1/4:=by norm_num

/-- A non-dyadic modulus can separate the same obstruction when
its coefficient pair no longer cancels. -/
theorem three_site_nonbinary_reject :
    ¬carryInteger (((3/3:ℕ):ℚ)/2+((2/3:ℕ):ℚ)/2+((1/3:ℕ):ℚ)/2):=by
  rintro ⟨z,hz⟩
  norm_num at hz
  have hh:(1:ℚ)=2*(z:ℚ):=by linarith
  have hh':(1:ℤ)=2*z:=by exact_mod_cast hh
  omega

theorem tight_gap_two_site_fixture :
    (3/5:ℚ)+(2/5:ℚ)=1 ∧
    (1:ℚ)/2+(3/5:ℚ)/3+(2/5:ℚ)/4+(1:ℚ)/5=1 ∧
    ¬carryInteger ((5:ℚ)*(3/5)+(3:ℚ)*(2/5)):=by
  refine ⟨by norm_num,by norm_num,?_⟩
  rintro ⟨z,hz⟩
  have hh:(21:ℚ)=5*(z:ℚ):=by linarith
  have hh':(21:ℤ)=5*z:=by exact_mod_cast hh
  omega

#print axioms three_site_all_binary_quotients
#print axioms three_site_fractional_mass
#print axioms three_site_nonbinary_reject
#print axioms tight_gap_two_site_fixture
end Erdos287
