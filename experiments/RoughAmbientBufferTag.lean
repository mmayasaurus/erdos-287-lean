import RoughAmbientRoots
namespace Erdos287
set_option maxHeartbeats 25000
set_option maxRecDepth 1000
theorem rough_ambient_buffer_tag (M Q W r e d g:ℕ)
    (he:0<e) (hW:0<W) (hg:0<g) (hr:0<r)
    (hQ:2^(4*e*r)≤Q) (hMlo:2^(4*g*r)≤M) (hM: M≤2^(4*d*r))
    (hsmall:(5*W)^(2*d+2)*2^((2*d+2)*(4*(2*d+2)*(2*d+2))+(2*d+2))≤2^r):
    (5*W)^(2*d+2)*(2^((2*d+2)*(4*(2*d+2)*(2*d+2))+(2*d+2))*(M/(Q*W))) <
      (Nat.sqrt (Q*W))^(2*d+2) := by
  have hs:2^(2*e*r)≤Nat.sqrt (Q*W):=(rough_ambient_roots M Q W r e g he hg hW hQ hMlo).2.1
  have hx:r+4*d*r<2*e*r*(2*d+2):=by
    have hh:1+4*d<2*e*(2*d+2):=by
      have h:=Nat.mul_le_mul_right (2*d+2) (show 2≤2*e by omega)
      nlinarith only [h]
    have h:=Nat.mul_lt_mul_of_pos_right hh hr
    nlinarith only [h]
  calc
    _=(5*W)^(2*d+2)*2^((2*d+2)*(4*(2*d+2)*(2*d+2))+(2*d+2))*(M/(Q*W)):=(Nat.mul_assoc _ _ _).symm
    _≤2^r*M:=Nat.mul_le_mul hsmall (Nat.div_le_self _ _)
    _≤2^r*2^(4*d*r):=Nat.mul_le_mul_left _ hM
    _=2^(r+4*d*r):=(pow_add 2 r (4*d*r)).symm
    _<2^(2*e*r*(2*d+2)):=Nat.pow_lt_pow_right (by decide) hx
    _=(2^(2*e*r))^(2*d+2):=pow_mul 2 (2*e*r) (2*d+2)
    _≤_:=Nat.pow_le_pow_left hs _
#print axioms rough_ambient_buffer_tag
end Erdos287
