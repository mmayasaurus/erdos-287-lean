import ActualTripleCarrier
open Classical
open scoped BigOperators
namespace Erdos287
/-- Multiply the cleared numerator by the product of its three
signs to pass from signed weights to signed cofactors. -/
theorem triple_sign_transform (a b c:ℕ) (u v w:Bool) (p:ℤ)
    (h:p∣changeSign u*(b:ℤ)*c+changeSign v*(a:ℤ)*c+changeSign w*(a:ℤ)*b):
    p∣(changeSign u*a)*(changeSign v*b)+(changeSign u*a)*(changeSign w*c)+(changeSign v*b)*(changeSign w*c):=by
  have hh:=dvd_mul_of_dvd_right h (changeSign u*changeSign v*changeSign w)
  convert hh using 1
  cases u <;> cases v <;> cases w <;> simp [changeSign] <;> ring

theorem sign_cofactor_abs (a:ℕ) (u:Bool):|changeSign u*a|=(a:ℤ):=by
  cases u <;> simp [changeSign,abs_of_nonneg (by positivity:(0:ℤ)≤a)]

theorem sign_cofactor_distinct (a b:ℕ) (u v:Bool) (hne:a≠b):
    changeSign u*a+changeSign v*b≠0:=by
  intro h
  have hh:changeSign u*a= -(changeSign v*b):=by linarith
  have h:=congrArg abs hh
  rw [abs_neg,sign_cofactor_abs,sign_cofactor_abs] at h
  exact hne (by exact_mod_cast h)

/-- Actual three-carrier grid neutrality forces an exact divisor
equation. Large primes give a zero quotient; the general case
has a narrow finite quotient menu. -/
theorem actual_three_carrier_factor (S:Finset ℕ) (pos:ℕ→Bool)
    (p e a b c K H:ℕ) (hp:p.Prime) (he:0<e)
    (ha:0<a∧a<p∧a≤H) (hb:0<b∧b<p∧b≤H) (hc:0<c∧c<p∧c≤H)
    (hab:a≠b) (hac:a≠c) (hbc:b≠c)
    (h1:p^e*a∈S) (h2:p^e*b∈S) (h3:p^e*c∈S)
    (hS:∀ n∈S,0<n)
    (hother:∀ n∈S,n≠p^e*a→n≠p^e*b→n≠p^e*c→¬p^e∣n)
    (hK:¬p^e∣K) (hg:(signedGridMass S pos).den∣K):
    let x:ℤ:=changeSign (pos (p^e*a))*a
    let y:ℤ:=changeSign (pos (p^e*b))*b
    let z:ℤ:=changeSign (pos (p^e*c))*c
    ∃ k:ℤ,|k| * p≤3*(H:ℤ)^2∧(x+z)*(y+z)=z^2+k*p∧z^2+k*p≠0:=by
  dsimp only
  have hn:=actual_three_carrier_numerator S pos p e a b c K hp he ⟨ha.1,ha.2.1⟩ ⟨hb.1,hb.2.1⟩ ⟨hc.1,hc.2.1⟩
    hab hac hbc h1 h2 h3 hS hother hK hg
  apply triple_signed_factor
  · exact_mod_cast hp.pos
  · rw [sign_cofactor_abs];exact_mod_cast ha.2.2
  · rw [sign_cofactor_abs];exact_mod_cast hb.2.2
  · rw [sign_cofactor_abs];exact_mod_cast hc.2.2
  · exact sign_cofactor_distinct a c _ _ hac
  · exact sign_cofactor_distinct b c _ _ hbc
  · exact triple_sign_transform a b c _ _ _ p hn
#print axioms triple_sign_transform
#print axioms actual_three_carrier_factor
end Erdos287
