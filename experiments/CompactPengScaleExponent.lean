import Mathlib.Tactic
namespace Erdos287.CompactPole
/-- The reduced exponent budget for Peng's equation (19) with
fixed dimension k. This is an arithmetic comparison only. -/
theorem compact_peng_scale_exponent (k:ℕ) (hk:12≤k) :
    1000*(k^8+3*k^6+6)<1024*k^8-3 := by
  have hk2:144≤k^2:=by nlinarith
  have hk6:144≤k^6:=by
    have h1: k^2≤k^6:=Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h1:3456*k^6≤24*k^8:=by
    have he:=Nat.mul_le_mul_right (24*k^6) hk2
    calc
      _ = 144*(24*k^6) := by ring
      _ ≤ k^2*(24*k^6) := he
      _ = _ := by ring
  have h2:6003<456*k^6:=by omega
  have hp:0<k^8:=by positivity
  have h3:3≤1024*k^8:=by omega
  omega

#print axioms compact_peng_scale_exponent
end Erdos287.CompactPole
