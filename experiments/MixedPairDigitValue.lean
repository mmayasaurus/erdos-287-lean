import FinitePrimePairCoverage
open scoped BigOperators
namespace Erdos287
/-- A pair with one site in the active p^j layer and the other
strictly below it always has a nonzero normalized digit, including
p=2. This avoids the parity obstruction of equal-layer pairs. -/
theorem mixed_pair_digit_value (M p j c d:ℕ) (hp:p.Prime)
    (hc:0<c) (hcc:c.Coprime p) (hcM:p^j*c≤M)
    (hd:0<d∧d≤M) (hdv:d.factorization p<j)
    (hj:j≤Nat.log p M):
    let b:=p^(Nat.log p M-j)
    let w:ℤ:=(Nat.lcmUpto M/(p^j*c):ℕ)-(Nat.lcmUpto M/d:ℕ)
    (b:ℤ)∣w ∧ (↑(w/(b:ℤ)):ZMod p)=((Nat.lcmUpto M/p^Nat.log p M:ℕ):ZMod p)*(c:ZMod p)⁻¹ := by
  letI : Fact p.Prime:=⟨hp⟩
  obtain ⟨h1,h1z⟩:=protected_lcm_normalized_digit M p j c hp hc hcc hcM hj
  let b:=p^(Nat.log p M-j)
  let u:=Nat.lcmUpto M/(p^j*c)
  let v:=Nat.lcmUpto M/d
  have hv:p^(Nat.log p M-(j-1))∣v:=protected_lcm_weight_dvd M p d (j-1) hp hd (by omega)
  have hpow:p^(Nat.log p M-(j-1))=b*p:=by
    dsimp [b];rw [←pow_succ];congr 1;omega
  rw [hpow] at hv
  have h2:b∣v:=dvd_trans (dvd_mul_right b p) hv
  have h1':(b:ℤ)∣(u:ℤ):=by exact_mod_cast h1
  have h2':(b:ℤ)∣(v:ℤ):=by exact_mod_cast h2
  change (b:ℤ)∣(u:ℤ)-v ∧ (↑(((u:ℤ)-v)/(b:ℤ)):ZMod p)=((Nat.lcmUpto M/p^Nat.log p M:ℕ):ZMod p)*(c:ZMod p)⁻¹
  refine ⟨dvd_sub h1' h2',?_⟩
  have hdiv:((u:ℤ)-v)/(b:ℤ)=(u:ℤ)/(b:ℤ)-(v:ℤ)/(b:ℤ):=by
    obtain ⟨x,hx⟩:=h1'
    obtain ⟨y,hy⟩:=h2'
    have hb:(b:ℤ)≠0:=by exact_mod_cast (pow_ne_zero _ hp.ne_zero)
    rw [hx,hy,←mul_sub,Int.mul_ediv_cancel_left _ hb,Int.mul_ediv_cancel_left _ hb,Int.mul_ediv_cancel_left _ hb]
  rw [hdiv,Int.cast_sub,←Int.natCast_div,←Int.natCast_div,Int.cast_natCast,Int.cast_natCast]
  have hv0:((v/b:ℕ):ZMod p)=0:=by
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    obtain ⟨k,hk⟩:=hv
    rw [hk, mul_assoc,Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
    exact dvd_mul_right _ _
  change (((u/b:ℕ):ZMod p)-((v/b:ℕ):ZMod p))=((Nat.lcmUpto M/p^Nat.log p M:ℕ):ZMod p)*(c:ZMod p)⁻¹
  rw [hv0,sub_zero,h1z]
#print axioms mixed_pair_digit_value
end Erdos287
