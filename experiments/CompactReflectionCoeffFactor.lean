import CompactReflectionSmallCoefficients
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem inverse_pair_coeff_wrap (p K i j B W:ℕ) [Fact p.Prime]
    (hi:0 < i) (hj:0 < j) (hib:i≤K) (hjb:j≤K) (hp:K < p)
    (c:ZMod p) (a:ℤ) (b:ℕ) (ha:a.natAbs≤W) (hb:0 < b) (hbB:b≤B) (hbp:b < p)
    (hc:(a:ZMod p)=(b:ZMod p)*c)
    (he:(i:ZMod p)⁻¹+(j:ZMod p)⁻¹=c):
    ∃ t:ℤ, t.natAbs≤(W*K^2+2*B*K)/p ∧
      (a*i-b)*(a*j-b)=(b:ℤ)^2+a*p*t ∧ (b:ℤ)^2+a*p*t≠0 := by
  have unit (x:ℕ) (hx:0 < x) (hxp:x < p):(x:ZMod p)≠0:=by
    intro h
    have hh: p∣x:=(ZMod.natCast_eq_zero_iff x p).mp h
    exact (not_le_of_gt hxp) (Nat.le_of_dvd hx hh)
  have hcross:(a:ZMod p)*(i:ZMod p)*(j:ZMod p)=(b:ZMod p)*((i:ZMod p)+(j:ZMod p)):=by
    rw [hc,←he]
    field_simp [unit i hi (hib.trans_lt hp),unit j hj (hjb.trans_lt hp)]
    <;> ring
  have heq:((a*i*j-(b:ℤ)*(i+j):ℤ):ZMod p)=0:=by
    push_cast
    linear_combination hcross
  obtain ⟨t,ht⟩: (p:ℤ)∣a*i*j-(b:ℤ)*(i+j):=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp heq
  have H1:(a*i*j:ℤ).natAbs≤W*K^2:=by
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    calc
      _≤W*K*K:=Nat.mul_le_mul (Nat.mul_le_mul ha hib) hjb
      _=_:=by ring
  have H2:((b:ℤ)*(i+j):ℤ).natAbs≤2*B*K:=by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    have hcast:((i:ℤ)+j).natAbs=i+j:=by exact Int.natAbs_natCast (i+j)
    rw [hcast]
    calc
      _≤B*(K+K):=Nat.mul_le_mul hbB (Nat.add_le_add hib hjb)
      _=_:=by ring
  have hnat:(a*i*j-(b:ℤ)*(i+j)).natAbs≤W*K^2+2*B*K:=by
    have h:=Int.natAbs_add_le (a*i*j) (-((b:ℤ)*(i+j)))
    rw [Int.natAbs_neg] at h
    exact h.trans (Nat.add_le_add H1 H2)
  rw [ht,Int.natAbs_mul,Int.natAbs_natCast] at hnat
  have htp:t.natAbs≤(W*K^2+2*B*K)/p:=(Nat.le_div_iff_mul_le (Fact.out : p.Prime).pos).2 (by simpa [Nat.mul_comm] using hnat)
  have hfactor:(a*i-b)*(a*j-b)=(b:ℤ)^2+a*p*t:=by
    nlinarith only [congrArg (fun x:ℤ=>a*x) ht]
  have hne:(b:ℤ)^2+a*p*t≠0:=by
    intro hzero
    have hcast:=congrArg (fun x:ℤ=>(x:ZMod p)) hzero
    push_cast at hcast
    simp only [ZMod.natCast_self, mul_zero, zero_mul, add_zero] at hcast
    exact (pow_ne_zero _ (unit b hb hbp)) hcast
  exact ⟨t,htp,hfactor,hne⟩

#print axioms inverse_pair_coeff_wrap
end Erdos287
