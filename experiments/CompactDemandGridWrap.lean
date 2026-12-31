import CompactDemandGridProductTransfer
import CompactReflectionSignedDivisor
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem inverse_grid_wrap_factor (p K E i j t:ℕ) [Fact p.Prime]
    (hE:0 < E) (hi:0 < i) (hj:0 < j) (hE' : E≤K) (hib:i≤K) (hjb:j≤K)
    (hp:K < p) (ht:0 < t) (htb:t≤4*E)
    (h:(i:ZMod p)⁻¹-(j:ZMod p)⁻¹=(t:ZMod p)*(E:ZMod p)⁻¹):
    ∃ m:ℤ,m.natAbs≤5*E*K^2/p ∧
      ((t:ℤ)*i-E)*((t:ℤ)*j+E)=-(E:ℤ)^2-(t:ℤ)*p*m ∧
      -(E:ℤ)^2-(t:ℤ)*p*m≠0 := by
  have unit (x:ℕ) (hx:0 < x) (hxb:x≤K):(x:ZMod p)≠0:=by
    intro hh
    have hd:p∣x:=(ZMod.natCast_eq_zero_iff x p).mp hh
    have :=Nat.le_of_dvd hx hd
    omega
  have hcross:((E*j:ℕ):ZMod p)=((E*i+t*i*j:ℕ):ZMod p):=by
    push_cast
    field_simp [unit i hi hib,unit j hj hjb,unit E hE hE'] at h
    linear_combination h
  let N:ℤ:=(E:ℤ)*j-(E:ℤ)*i-(t:ℤ)*i*j
  have hz:(N:ZMod p)=0:=by
    dsimp [N]
    push_cast
    push_cast at hcross
    linear_combination hcross
  obtain ⟨m,hm⟩: (p:ℤ)∣N:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have H1:E*j≤5*E*K^2:=by
    have :=Nat.mul_le_mul_left E hjb
    nlinarith [Nat.mul_le_mul_left E (Nat.le_mul_self K)]
  have H2:E*i+t*i*j≤5*E*K^2:=by
    calc
      _≤E*K+(4*E)*K*K:=Nat.add_le_add (Nat.mul_le_mul_left E hib) (Nat.mul_le_mul (Nat.mul_le_mul htb hib) hjb)
      _≤_:=by nlinarith [Nat.mul_le_mul_left E (Nat.le_mul_self K)]
  have h1:(E:ℤ)*j≤(5*E*K^2:ℕ):=by exact_mod_cast H1
  have h2:(E:ℤ)*i+t*i*j≤(5*E*K^2:ℕ):=by exact_mod_cast H2
  have h3:0≤(E:ℤ)*j:=by positivity
  have h4:0≤(E:ℤ)*i+t*i*j:=by positivity
  have hn:N.natAbs≤5*E*K^2:=by dsimp [N];omega
  rw [hm,Int.natAbs_mul,Int.natAbs_natCast] at hn
  have hmb:m.natAbs≤5*E*K^2/p:=(Nat.le_div_iff_mul_le (Fact.out : p.Prime).pos).2 (by simpa [Nat.mul_comm] using hn)
  have hf:((t:ℤ)*i-E)*((t:ℤ)*j+E)=-(E:ℤ)^2-(t:ℤ)*p*m:=by
    dsimp [N] at hm
    nlinarith only [congrArg (fun x:ℤ=>(t:ℤ)*x) hm]
  have hne:-(E:ℤ)^2-(t:ℤ)*p*m≠0:=by
    intro hz
    have hc:=congrArg (fun x:ℤ=>(x:ZMod p)) hz
    push_cast at hc
    simp only [ZMod.natCast_self,mul_zero,zero_mul,sub_zero,neg_eq_zero] at hc
    exact pow_ne_zero _ (unit E hE hE') hc
  exact ⟨m,hmb,hf,hne⟩

#print axioms inverse_grid_wrap_factor
end Erdos287
