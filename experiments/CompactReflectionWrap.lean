import CompactReflectionUniform
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem inverse_pair_cross_mod (p K i j l n:ℕ) [Fact p.Prime]
    (hi:0 < i) (hj:0 < j) (hl:0 < l) (hn:0 < n)
    (hib:i≤K) (hjb:j≤K) (hlb:l≤K) (hnb:n≤K) (hp:K < p)
    (he:(i:ZMod p)⁻¹+(j:ZMod p)⁻¹=(l:ZMod p)⁻¹+(n:ZMod p)⁻¹):
    (((i+j)*l*n:ℕ):ZMod p)=(((l+n)*i*j:ℕ):ZMod p) := by
  have unit (x:ℕ) (hx:0 < x) (hxb:x≤K):(x:ZMod p)≠0:=by
    intro h
    have hh: p∣x:=(ZMod.natCast_eq_zero_iff x p).mp h
    have hh':p≤x:=Nat.le_of_dvd hx hh
    omega
  push_cast
  field_simp [unit i hi hib,unit j hj hjb,unit l hl hlb,unit n hn hnb] at he
  linear_combination he

theorem inverse_pair_wrap (p K i j l n:ℕ) [Fact p.Prime]
    (hi:0 < i) (hj:0 < j) (hl:0 < l) (hn:0 < n)
    (hib:i≤K) (hjb:j≤K) (hlb:l≤K) (hnb:n≤K) (hp:K < p)
    (he:(i:ZMod p)⁻¹+(j:ZMod p)⁻¹=(l:ZMod p)⁻¹+(n:ZMod p)⁻¹):
    ∃ t:ℤ, t.natAbs≤2*K^3/p ∧
      ((l+n:ℕ):ℤ)*i*j-((l*n:ℕ):ℤ)*(i+j)=(p:ℤ)*t ∧
      (((l+n:ℕ):ℤ)*i-l*n)*(((l+n:ℕ):ℤ)*j-l*n)=((l*n:ℕ):ℤ)^2+((l+n:ℕ):ℤ)*p*t ∧
      ((l*n:ℕ):ℤ)^2+((l+n:ℕ):ℤ)*p*t ≠ 0 := by
  have hcross:=inverse_pair_cross_mod p K i j l n hi hj hl hn hib hjb hlb hnb hp he
  let a:ℤ:=(l+n:ℕ)
  let b:ℤ:=(l*n:ℕ)
  have heq:((a*i*j-b*(i+j):ℤ):ZMod p)=0:=by
    dsimp [a,b]
    push_cast
    push_cast at hcross
    linear_combination -hcross
  obtain ⟨t,ht⟩: (p:ℤ)∣a*i*j-b*(i+j):=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp heq
  have H1:(l+n)*i*j≤2*K^3:=by
    calc
      _≤(K+K)*K*K:=Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add hlb hnb) hib) hjb
      _=_:=by ring
  have H2:(i+j)*l*n≤2*K^3:=by
    calc
      _≤(K+K)*K*K:=Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add hib hjb) hlb) hnb
      _=_:=by ring
  have hb1:0≤a*i*j:=by dsimp [a]; positivity
  have hb2:0≤b*(i+j):=by dsimp [b]; positivity
  have hb3:a*i*j≤(2*K^3:ℕ):=by dsimp [a]; exact_mod_cast H1
  have hb4:b*(i+j)≤(2*K^3:ℕ):=by
    dsimp [b]
    have h':l*n*(i+j)≤2*K^3:=by nlinarith only [H2]
    exact_mod_cast h'
  have hnat:(a*i*j-b*(i+j)).natAbs≤2*K^3:=by omega
  rw [ht,Int.natAbs_mul,Int.natAbs_natCast] at hnat
  have htp:t.natAbs≤2*K^3/p:=(Nat.le_div_iff_mul_le (Fact.out : p.Prime).pos).2 (by simpa [Nat.mul_comm] using hnat)
  have hfactor:(a*i-b)*(a*j-b)=b^2+a*p*t:=by
    nlinarith only [congrArg (fun x:ℤ=>a*x) ht]
  have hunit (x:ℕ) (hx:0 < x) (hxb:x≤K):(x:ZMod p)≠0:=by
    intro hh
    have hdiv:= (ZMod.natCast_eq_zero_iff x p).mp hh
    have hle:=Nat.le_of_dvd hx hdiv
    omega
  have hne:b^2+a*p*t≠0:=by
    intro hzero
    have hcast:=congrArg (fun x:ℤ=>(x:ZMod p)) hzero
    dsimp [a,b] at hcast
    push_cast at hcast
    simp only [ZMod.natCast_self, mul_zero, zero_mul, add_zero] at hcast
    exact (pow_ne_zero _ (mul_ne_zero (hunit l hl hlb) (hunit n hn hnb))) hcast
  exact ⟨t,htp,ht,hfactor,hne⟩

#print axioms inverse_pair_cross_mod
#print axioms inverse_pair_wrap
end Erdos287
