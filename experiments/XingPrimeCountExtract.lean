import XingArbitraryEndpointSupply
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- Remove the logarithm and the two excluded primes from the PNT count. -/
theorem xing_prime_count_extract (j n:ℕ)
    (hlarge:16*(j+1)≤2^j)
    (hc:(2:ℝ)^j/4≤((n+2:ℕ):ℝ)*Real.log (2^(j+1):ℕ)) :
    (2:ℝ)^j≤8*(j+1:ℕ)*(n:ℝ) := by
  have hlog : Real.log ((2^(j+1):ℕ):ℝ)≤(j+1:ℕ) := by
    push_cast
    rw [Real.log_pow]
    have h2:Real.log 2≤1:=by
      have h:=Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      linarith
    have hh:=mul_le_mul_of_nonneg_left h2 (show 0≤(j:ℝ)+1 by positivity)
    push_cast
    linarith
  have hn : 0≤((n+2:ℕ):ℝ):=by positivity
  have h1:=hc.trans (mul_le_mul_of_nonneg_left hlog hn)
  have h2:(16:ℝ)*(j+1:ℕ)≤(2:ℝ)^j:=by exact_mod_cast hlarge
  push_cast at h1 h2 ⊢
  nlinarith

/-- An integer power-budget lower bound for the product count. No
asymptotic hidden constants: b pays for the prime-count and binomial loss. -/
theorem xing_prime_product_power_count (j n r b:ℕ)
    (hr:0<r) (hb:b≤j) (hlarge:16*(j+1)≤2^j)
    (hcost:16*(j+1)*r≤2^b)
    (hc:(2:ℝ)^j/4≤((n+2:ℕ):ℝ)*Real.log (2^(j+1):ℕ)) :
    2^((j-b)*r)≤n.choose r := by
  have hp:=xing_prime_count_extract j n hlarge hc
  have hpN:2^j≤8*(j+1)*n:=by exact_mod_cast hp
  have heq:2^(j-b)*2^b=2^j:=by rw [←pow_add,Nat.sub_add_cancel hb]
  have hmul:2^(j-b)*(16*(j+1)*r)≤8*(j+1)*n:=by
    calc
      _≤2^(j-b)*2^b:=Nat.mul_le_mul_left _ hcost
      _=2^j:=heq
      _≤_:=hpN
  have hx:2*2^(j-b)*r≤n:=by
    apply Nat.le_of_mul_le_mul_left (c:=8*(j+1)) _ (by positivity)
    convert hmul using 1 <;> ring
  have hpos:0<(2:ℕ)^(j-b):=by positivity
  have hnr:r*2^(j-b)≤n+1-r:=by
    have hrr:r≤r*2^(j-b):=by simpa using Nat.mul_le_mul_left r (show 1≤(2:ℕ)^(j-b) by omega)
    have hxx:2*(r*2^(j-b))≤n:=by convert hx using 1 <;> ring
    omega
  have hrat:((2:ℚ)^(j-b))≤((n+1-r:ℕ):ℚ)/(r:ℚ):=by
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast (show 2^(j-b)*r≤n+1-r by simpa [mul_comm] using hnr)
  have hpow := pow_le_pow_left₀ (by positivity : (0:ℚ)≤(2:ℚ)^(j-b)) hrat r
  have hfinal := hpow.trans (xing_binomial_lower n r hr)
  rw [←pow_mul] at hfinal
  exact_mod_cast hfinal

#print axioms xing_prime_count_extract
#print axioms xing_prime_product_power_count
end Erdos287
