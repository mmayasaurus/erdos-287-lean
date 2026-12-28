import DyadicPartnerGridChoices
open scoped BigOperators
namespace Erdos287
/-- A dyadic grid comparable to the square root of the cofactor
target exists without prime-gap information. -/
theorem dyadic_partner_scale (Q W H Y:ℕ)
    (hW:0<W)(hQ:0<Q)
    (hlarge:16≤Q*W)
    (hbuf:Y*(4*Nat.sqrt (Q*W)+2*H+10)<Q):
    ∃ k T:ℕ,0<k∧2^k≤T∧Y*T<Q∧
      2^k≤Nat.sqrt (Q*W) ∧
      ∀ q:ℕ,W≤q→q≤2*W→Q*q/2^k+2*H+2≤T := by
  let X:=Nat.sqrt (Q*W)
  let k:=Nat.log 2 X
  let T:=4*X+2*H+10
  have hX:4≤X:=by
    exact Nat.le_sqrt.mpr (by simpa using hlarge)
  have hX0:0<X:=by omega
  have hk:0<k:=by
    have h:=Nat.le_log_of_pow_le (by decide : 1<2) (show 2^1≤X by simpa using (show 2≤X by omega))
    exact Nat.lt_of_lt_of_le (by decide : 0<1) h
  have hd:2^k≤X:=Nat.pow_log_le_self _ hX0.ne'
  have hd0:0<2^k:=pow_pos (by decide) _
  have hdhi:X<2*2^k:=by
    have hh:=Nat.lt_pow_succ_log_self (by decide : 1<2) X
    rw [pow_succ,Nat.mul_comm] at hh
    exact hh
  refine ⟨k,T,hk,by dsimp [T];omega,hbuf,hd,?_⟩
  intro q hq hq'
  have hXsq:(Q*W)<(X+1)^2:=by
    exact Nat.sqrt_lt'.mp (show Nat.sqrt (Q*W)<X+1 by dsimp [X];omega)
  have hqM:Q*q≤2*(Q*W):=by nlinarith only [Nat.mul_le_mul_left Q hq']
  -- The floor sqrt introduces a small additive slack; use
  -- 4X+8 instead of 4X in the bound.
  have hc:Q*q< (4*X+8)*2^k:=by
    have h1:2*(Q*W)<2*(X+1)^2:=Nat.mul_lt_mul_of_pos_left hXsq (by decide)
    have h2:2*(X+1)^2≤(4*X+8)*2^k:=by
      have hh:=Nat.mul_le_mul_left (2*X+4) (show X+1≤2*2^k by omega)
      nlinarith only [hh]
    omega
  have hc':Q*q/2^k<4*X+8:=(Nat.div_lt_iff_lt_mul hd0).2 hc
  dsimp [T]
  omega
#print axioms dyadic_partner_scale
end Erdos287
