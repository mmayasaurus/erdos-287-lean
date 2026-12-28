import FinitePrimePairCoverage
open scoped BigOperators
namespace Erdos287
/-- A pair with one site in the active p^j layer and the other
strictly below it always has a nonzero normalized digit, including
p=2. This avoids the parity obstruction of equal-layer pairs. -/
theorem mixed_pair_digit (M p j c d:ℕ) (hp:p.Prime)
    (hc:0<c) (hcc:c.Coprime p) (hcM:p^j*c≤M)
    (hd:0<d∧d≤M) (hdv:d.factorization p<j)
    (hj:j≤Nat.log p M):
    let b:=p^(Nat.log p M-j)
    let w:ℤ:=(Nat.lcmUpto M/(p^j*c):ℕ)-(Nat.lcmUpto M/d:ℕ)
    (b:ℤ)∣w ∧ (↑(w/(b:ℤ)):ZMod p)≠0 := by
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
  change (b:ℤ)∣(u:ℤ)-v ∧ (↑(((u:ℤ)-v)/(b:ℤ)):ZMod p)≠0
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
  change (((u/b:ℕ):ZMod p)-((v/b:ℕ):ZMod p))≠0
  rw [hv0,sub_zero,h1z]
  apply mul_ne_zero (protected_lcm_unit M p hp)
  have hunit:(c:ZMod p)≠0:=by intro hz;have hh:=ZMod.coe_mul_inv_eq_one c hcc;rw [hz,zero_mul] at hh;exact zero_ne_one hh
  exact inv_ne_zero hunit

/-- For p=2 both odd cofactors have inverse residue one. An
equal-valuation switch cannot repair the next dyadic digit. -/
theorem equal_layer_dyadic_pair_zero (M j c d:ℕ)
    (hc:0<c)(hd:0<d)(hcc:c.Coprime 2)(hdc:d.Coprime 2)
    (hcM:2^j*c≤M)(hdM:2^j*d≤M)(hj:j≤Nat.log 2 M):
    let b:=2^(Nat.log 2 M-j)
    let w:ℤ:=(Nat.lcmUpto M/(2^j*c):ℕ)-(Nat.lcmUpto M/(2^j*d):ℕ)
    (b:ℤ)∣w ∧ (↑(w/(b:ℤ)):ZMod 2)=0 := by
  obtain ⟨h1,h1z⟩:=protected_lcm_normalized_digit M 2 j c (by decide) hc hcc hcM hj
  obtain ⟨h2,h2z⟩:=protected_lcm_normalized_digit M 2 j d (by decide) hd hdc hdM hj
  let b:=2^(Nat.log 2 M-j)
  let u:=Nat.lcmUpto M/(2^j*c)
  let v:=Nat.lcmUpto M/(2^j*d)
  have h1':(b:ℤ)∣(u:ℤ):=by exact_mod_cast h1
  have h2':(b:ℤ)∣(v:ℤ):=by exact_mod_cast h2
  change (b:ℤ)∣(u:ℤ)-v ∧ (↑(((u:ℤ)-v)/(b:ℤ)):ZMod 2)=0
  refine ⟨dvd_sub h1' h2',?_⟩
  have hdiv:((u:ℤ)-v)/(b:ℤ)=(u:ℤ)/(b:ℤ)-(v:ℤ)/(b:ℤ):=by
    obtain ⟨x,hx⟩:=h1'
    obtain ⟨y,hy⟩:=h2'
    have hb:(b:ℤ)≠0:=by positivity
    rw [hx,hy,←mul_sub,Int.mul_ediv_cancel_left _ hb,Int.mul_ediv_cancel_left _ hb,Int.mul_ediv_cancel_left _ hb]
  rw [hdiv,Int.cast_sub,←Int.natCast_div,←Int.natCast_div,Int.cast_natCast,Int.cast_natCast]
  change (((u/b:ℕ):ZMod 2)-((v/b:ℕ):ZMod 2))=0
  rw [h1z,h2z]
  have hcu:(c:ZMod 2)≠0:=by intro hz;have hh:=ZMod.coe_mul_inv_eq_one c hcc;rw [hz,zero_mul] at hh;exact zero_ne_one hh
  have hdu:(d:ZMod 2)≠0:=by intro hz;have hh:=ZMod.coe_mul_inv_eq_one d hdc;rw [hz,zero_mul] at hh;exact zero_ne_one hh
  have hcase:∀ x:ZMod 2,x≠0→x=1:=by decide
  rw [hcase _ hcu,hcase _ hdu,sub_self]
#print axioms mixed_pair_digit
#print axioms equal_layer_dyadic_pair_zero
end Erdos287
