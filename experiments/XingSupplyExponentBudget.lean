import XingPrimeCountExtract
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- Convert the variable prime-band binomial count into a uniform lower
power bound for the actual smooth supply. -/
theorem xing_supply_power_budget (z j r b n N:ℕ)
    (hr:0<r) (hb:b≤j) (hlarge:16*(j+1)≤2^j)
    (hcost:16*(j+1)*r≤2^b)
    (hc:(2:ℝ)^j/4≤((n+2:ℕ):ℝ)*Real.log (2^(j+1):ℕ))
    (hN:2^(j/2)*n.choose r≤N)
    (hscale:4*z<4*(r*j)+4*j) :
    2^(z-(j+b*r))≤N := by
  have hchoose:=xing_prime_product_power_count j n r b hr hb hlarge hcost hc
  have hp:2^(j/2+(j-b)*r)≤N:=by
    rw [pow_add]
    exact (Nat.mul_le_mul_left _ hchoose).trans hN
  have hdiff:(j-b)*r+b*r=j*r:=by
    rw [←Nat.add_mul,Nat.sub_add_cancel hb]
  have hmul:r*j=j*r:=Nat.mul_comm _ _
  have hle:z-(j+b*r)≤j/2+(j-b)*r:=by omega
  exact (Nat.pow_le_pow_right (by decide) hle).trans hp

#print axioms xing_supply_power_budget
end Erdos287
