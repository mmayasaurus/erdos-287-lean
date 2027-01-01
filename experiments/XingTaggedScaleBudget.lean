import XingSmallTagPowers
import XingDyadicSupplyScales
namespace Erdos287

/-- Tags based on 3 and 5 cost at most 15 K². A cofactor
interval of binary width j/2+2b+10 can pay for both tags,
retaining 2^(j/2) squarefree q-free cofactors up to its error. -/
theorem xing_tagged_dyadic_budget (j b K L R:ℕ)
    (hK:K≤2^b) (hprod:L*R≤15*K^2):
    2*(L*R)*(10*2^(j/2)+1)+2≤2^(j/2+2*b+10) := by
  have hK2:K^2≤(2^b)^2:=Nat.pow_le_pow_left hK _
  have h2:(2^b:ℕ)^2=2^(2*b):=by rw [←pow_mul,mul_comm]
  rw [h2] at hK2
  have hLR:L*R≤15*2^(2*b):=hprod.trans (Nat.mul_le_mul_left _ hK2)
  have h1:0<(2:ℕ)^(j/2):=by positivity
  have h2':0<(2:ℕ)^(2*b):=by positivity
  calc
    _≤2*(15*2^(2*b))*(10*2^(j/2)+1)+2:=Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hLR)) _
    _≤1024*(2^(j/2)*2^(2*b)):=by nlinarith
    _=_:=by rw [pow_add,pow_add];norm_num;ring

/-- The explicit tagged progression density pays for the desired
binary cofactor count at every band size. -/
theorem xing_tagged_dyadic_density (j:ℕ):
    ((2^(j/2):ℕ):ℝ)+((2^j:ℕ).sqrt:ℝ)+1≤(5:ℝ)*(10*2^(j/2):ℕ)/12 := by
  have hs:(2^j:ℕ).sqrt≤2^(j/2+1):=by
    apply le_of_lt
    apply Nat.sqrt_lt'.mpr
    have he:j<2*(j/2+1):=by omega
    have hh:(2:ℕ)^j<2^(2*(j/2+1)):=Nat.pow_lt_pow_right (by decide) he
    rw [Nat.mul_comm 2,pow_mul] at hh
    exact hh
  have hr:((2^j:ℕ).sqrt:ℝ)≤((2^(j/2+1):ℕ):ℝ):=by exact_mod_cast hs
  have hp:(1:ℝ)≤((2^(j/2):ℕ):ℝ):=by exact_mod_cast Nat.one_le_pow (j/2) 2 (by decide)
  push_cast
  push_cast at hr hp
  rw [pow_succ] at hr
  nlinarith

#print axioms xing_tagged_dyadic_budget
#print axioms xing_tagged_dyadic_density
end Erdos287
