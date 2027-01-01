import XingAutomaticOverhead
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- At the explicit scale z with r chosen as its base-two logarithm,
the overhead required by the arbitrary-endpoint theorem is automatic. -/
theorem xing_log_scale_cost (z c:ℕ) (hz:0<z) :
    let r:=Nat.log 2 z+1
    16*(z+1)*r≤2^(4*(r+c+12)) := by
  dsimp
  let a:=Nat.log 2 z+1
  have ha:0<a:=by dsimp [a]; omega
  have hzlt:z<2^a:=Nat.lt_pow_succ_log_self (by decide) z
  have h1:z+1≤2^a:=by omega
  have h2:a≤2^a:=Nat.le_of_lt Nat.lt_two_pow_self
  have h3:16*(z+1)*a≤16*2^a*2^a:=Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
  have heq:16*2^a*2^a=2^(4+a+a):=by rw [pow_add (2:ℕ) (4+a) a,pow_add (2:ℕ) 4 a]; norm_num
  rw [heq] at h3
  exact h3.trans (Nat.pow_le_pow_right (by decide) (by omega))

/-- The loss from a prime-band overhead is at most twice the logarithmic
scale parameter plus a fixed constant. -/
theorem xing_log_scale_overhead (z:ℕ) (hz:0<z) :
    let r:=Nat.log 2 z+1
    Nat.log 2 (16*(z+1)*r)+1≤2*r+5 := by
  dsimp
  let r:=Nat.log 2 z+1
  have hzlt:z<2^r:=Nat.lt_pow_succ_log_self (by decide) z
  have h1:z+1≤2^r:=by omega
  have h2:r≤2^r:=Nat.le_of_lt Nat.lt_two_pow_self
  have h3:16*(z+1)*r≤16*2^r*2^r:=Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
  have heq:16*2^r*2^r=2^(4+r+r):=by rw [pow_add (2:ℕ) (4+r) r,pow_add (2:ℕ) 4 r]; norm_num
  rw [heq] at h3
  have hlog:Nat.log 2 (16*(z+1)*r)≤4+r+r:=(Nat.log_mono_right h3).trans_eq (Nat.log_pow (by decide) _)
  change Nat.log 2 (16*(z+1)*r)+1≤2*r+5
  omega

#print axioms xing_log_scale_cost
#print axioms xing_log_scale_overhead
end Erdos287
