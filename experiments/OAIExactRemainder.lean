import XingUniformProductSupply
namespace Erdos287
set_option maxHeartbeats 500000

/-- The short-Egyptian-fractions paper's exact remainder reduction:
if t divides M, use one unit fraction and a smaller numerator. -/
theorem oai_remainder_identity (u M Q t z h:ℕ)
    (hu:0<u) (hM:0<M) (hQ:0<Q) (ht:0<t) (hz:0<z)
    (htM:t∣M) (he:u*z=Q*t+h) :
    (u:ℚ)/(M*Q)=1/(((M/t:ℕ):ℚ)*z)+(h:ℚ)/(z*M*Q) := by
  have hdivNat:(M/t)*t=M:=Nat.div_mul_cancel htM
  have hdiv:((M/t:ℕ):ℚ)*(t:ℚ)=M:=by exact_mod_cast hdivNat
  have hd0 : 0<M/t:=Nat.div_pos (Nat.le_of_dvd hM htM) ht
  have hzR:(z:ℚ)≠0:=by exact_mod_cast hz.ne'
  have hMR:(M:ℚ)≠0:=by exact_mod_cast hM.ne'
  have hQR:(Q:ℚ)≠0:=by exact_mod_cast hQ.ne'
  have hdR:((M/t:ℕ):ℚ)≠0:=by exact_mod_cast hd0.ne'
  have heR:(u:ℚ)*z=(Q:ℚ)*t+h:=by exact_mod_cast he
  field_simp
  linear_combination ((M/t:ℕ):ℚ)*heR + (Q:ℚ)*hdiv

#print axioms oai_remainder_identity
end Erdos287
