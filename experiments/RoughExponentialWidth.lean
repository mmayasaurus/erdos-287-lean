import RoughAmbientWidth
namespace Erdos287
set_option maxHeartbeats 40000
theorem rough_exponential_width (M Q W r f g h:ℕ)
    (hfg:h+f+1≤g) (hQ:Q≤2^(4*f*r)) (hW:W≤2^r)
    (hM:2^(4*g*r)≤M) (hA:0<Q*W):
    2^((4*h+2)*r)≤M/(Q*W) := by
  apply (Nat.le_div_iff_mul_le hA).mpr
  have hex:(4*h+2)*r+(4*f*r+r)≤4*g*r:=by
    have h1:4*h+2+(4*f+1)≤4*g:=by omega
    calc
      _=(4*h+2+(4*f+1))*r:=by ring
      _≤_:=Nat.mul_le_mul_right _ h1
  calc
    _≤2^((4*h+2)*r)*(2^(4*f*r)*2^r):=Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hW)
    _=2^((4*h+2)*r)*2^(4*f*r+r):=congrArg (fun x:ℕ=>2^((4*h+2)*r)*x) (pow_add 2 (4*f*r) r).symm
    _=2^((4*h+2)*r+(4*f*r+r)):=(pow_add 2 _ _).symm
    _≤2^(4*g*r):=Nat.pow_le_pow_right (by decide) hex
    _≤M:=hM
#print axioms rough_exponential_width
end Erdos287
