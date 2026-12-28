import ProtectedLCMDigit
import PairSubsetMassNear
import RowCauchySaturation
open scoped BigOperators
namespace Erdos287

/-- A switch between two cofactor sites of the same prime-power row
preserves the row's preceding digits. Its next digit is a nonzero
unit times the difference of the two inverse cofactors, provided the
cofactors differ modulo p. -/
theorem pair_digit_difference (M p j c d:ℕ) (hp:p.Prime)
    (hc:0<c) (hd:0<d) (hcc:c.Coprime p) (hdc:d.Coprime p)
    (hcM:p^j*c≤M) (hdM:p^j*d≤M) (hj:j≤Nat.log p M)
    (hne:(c:ZMod p)≠(d:ZMod p)):
    let b:=p^(Nat.log p M-j)
    let w:ℤ:=(Nat.lcmUpto M/(p^j*c):ℕ)-(Nat.lcmUpto M/(p^j*d):ℕ)
    (b:ℤ)∣w ∧ (↑(w/(b:ℤ)):ZMod p)≠0 := by
  letI : Fact p.Prime:=⟨hp⟩
  obtain ⟨h1,h1z⟩:=protected_lcm_normalized_digit M p j c hp hc hcc hcM hj
  obtain ⟨h2,h2z⟩:=protected_lcm_normalized_digit M p j d hp hd hdc hdM hj
  let b:=p^(Nat.log p M-j)
  let u:=Nat.lcmUpto M/(p^j*c)
  let v:=Nat.lcmUpto M/(p^j*d)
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
  change (((Nat.lcmUpto M/(p^j*c))/p^(Nat.log p M-j):ℕ):ZMod p)-
    (((Nat.lcmUpto M/(p^j*d))/p^(Nat.log p M-j):ℕ):ZMod p)≠0
  rw [h1z,h2z,←mul_sub]
  apply mul_ne_zero (protected_lcm_unit M p hp)
  exact sub_ne_zero.mpr (fun he=>hne (inv_injective he))

/-- Normalized digit of any lower-layer switch is unchanged by
choosing the two-site alternative, if each site has valuation below
the layer in question. -/
theorem pair_difference_preserves (M p j c d:ℕ) (hp:p.Prime)
    (hc:0<c∧c≤M) (hd:0<d∧d≤M)
    (hcv:c.factorization p≤j)(hdv:d.factorization p≤j):
    (↑(p^(Nat.log p M-j):ℕ):ℤ)∣((Nat.lcmUpto M/c:ℕ):ℤ)-(Nat.lcmUpto M/d:ℕ) := by
  apply dvd_sub <;> exact_mod_cast protected_lcm_weight_dvd M p _ j hp (by assumption) (by assumption)
#print axioms pair_digit_difference
#print axioms pair_difference_preserves
end Erdos287
