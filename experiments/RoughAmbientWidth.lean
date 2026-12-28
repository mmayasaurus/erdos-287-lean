import Mathlib.Tactic
namespace Erdos287
set_option maxHeartbeats 18000
set_option maxRecDepth 1000
/-- Separate the exponent arithmetic from powers to avoid expansion
of symbolic natural-number exponents in the arithmetic tactic. -/
theorem ambient_pow_width_exponent (r f g:ℕ) (hf:f<g):
    r+(4*f*r+r)≤4*g*r := by
  have hh:4*f+2≤4*g:=by omega
  calc
    _=(4*f+2)*r:=by ring
    _≤4*g*r:=Nat.mul_le_mul_right r hh

theorem rough_ambient_width (M Q W r f g:ℕ)
    (hf:f<g) (hQ:Q≤2^(4*f*r)) (hW:W≤2^r)
    (hM:2^(4*g*r)≤M) (hA:0<Q*W):
    2^r≤M/(Q*W) := by
  apply (Nat.le_div_iff_mul_le hA).mpr
  calc
    _≤2^r*(2^(4*f*r)*2^r):=Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hW)
    _=2^r*2^(4*f*r+r):=congrArg (fun x:ℕ=>2^r*x) (pow_add 2 (4*f*r) r).symm
    _=2^(r+(4*f*r+r)):=(pow_add 2 r (4*f*r+r)).symm
    _≤2^(4*g*r):=Nat.pow_le_pow_right (by decide) (ambient_pow_width_exponent r f g hf)
    _≤M:=hM
#print axioms rough_ambient_width
end Erdos287
