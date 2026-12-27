import QuadrupleExactGeometry
open scoped BigOperators
namespace Erdos287
/-- If two denominators are coprime, their reciprocal sum's
reduced denominator is the product, by unique prime carriers
in a two-site positive signed grid. -/
theorem coprime_pair_sum_den (a b:ℕ) (ha:0<a) (hb:0<b) (hc:a.Coprime b):
    ((1:ℚ)/a+1/b).den=a*b:=by
  have hden:((1:ℚ)/a+1/b).den∣a*b:=by
    have h1:=Rat.add_den_dvd_lcm ((1:ℚ)/a) ((1:ℚ)/b)
    rw [one_div,one_div,Rat.inv_natCast_den_of_pos ha,Rat.inv_natCast_den_of_pos hb] at h1
    simpa [one_div] using h1.trans (Nat.lcm_dvd_mul a b)
  apply Nat.dvd_antisymm hden
  by_cases he:a=b
  · subst b
    have hh:a=1:=by simpa using hc
    simp [hh]
  have hlcm:({a,b}:Finset ℕ).lcm id=a*b:=by
    simp only [Finset.lcm_insert,Finset.lcm_singleton,id_eq]
    simpa [lcm_eq_nat_lcm] using Nat.Coprime.lcm_eq_mul hc
  have hsum:signedGridMass ({a,b}:Finset ℕ) (fun _=>true)=(1:ℚ)/a+1/b:=by
    simp [signedGridMass,Finset.sum_insert,he]
  rw [←hsum,←hlcm]
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p e hp hd
  by_cases h0:e=0
  · simp [h0]
  have hpos:∀ n∈({a,b}:Finset ℕ),0<n:=by intro n hn;simp at hn;rcases hn with rfl|rfl <;> assumption
  obtain ⟨n,hn,hdn⟩:=prime_power_lcm_carrier {a,b} p e hp (by omega) hpos hd
  have huni:∀ m∈({a,b}:Finset ℕ),m≠n→¬p^e∣m:=by
    intro m hm hmn hdm
    have hpd:p∣p^e:=dvd_pow_self p (by omega)
    have hn':p∣n:=hpd.trans hdn
    have hm':p∣m:=hpd.trans hdm
    simp at hn hm
    rcases hn with rfl|rfl <;> rcases hm with rfl|rfl
    · contradiction
    · have hh:=Nat.dvd_gcd hn' hm'
      rw [hc.gcd_eq_one] at hh
      exact hp.not_dvd_one hh
    · have hh:=Nat.dvd_gcd hm' hn'
      rw [hc.gcd_eq_one] at hh
      exact hp.not_dvd_one hh
    · contradiction
  exact signed_unique_power_survives {a,b} (fun _=>true) n p e hp (by omega) hn hpos hdn huni

/-- Two equal coprime pair masses must have equal product and
sum, so the unordered pairs are identical. -/
theorem quadruple_coprime_pairs_rigid (a b c d:ℕ)
    (ha:0<a) (hb:0<b) (hc:0<c) (hd:0<d)
    (hab:a.Coprime b) (hcd:c.Coprime d)
    (hs:(1:ℚ)/a+1/b=1/c+1/d):
    (a=c∧b=d)∨(a=d∧b=c):=by
  have he:=congrArg Rat.den hs
  rw [coprime_pair_sum_den a b ha hb hab,coprime_pair_sum_den c d hc hd hcd] at he
  have heQ:(a:ℚ)*b=(c:ℚ)*d:=by exact_mod_cast he
  have hsumQ:(a:ℚ)+b=(c:ℚ)+d:=by
    have h1: (a:ℚ)≠0:=by exact_mod_cast ha.ne'
    have h2: (b:ℚ)≠0:=by exact_mod_cast hb.ne'
    have h3: (c:ℚ)≠0:=by exact_mod_cast hc.ne'
    have h4: (d:ℚ)≠0:=by exact_mod_cast hd.ne'
    have hL:(1:ℚ)/a+1/b=((a:ℚ)+b)/((a:ℚ)*b):=by field_simp;ring
    have hR:(1:ℚ)/c+1/d=((c:ℚ)+d)/((c:ℚ)*d):=by field_simp;ring
    rw [hL,hR,heQ] at hs
    exact (div_left_inj' (mul_ne_zero h3 h4)).mp hs
  have hsum:a+b=c+d:=by exact_mod_cast hsumQ
  have hroot:((a:ℤ)-c)*((a:ℤ)-d)=0:=by
    have ha1:(a:ℤ)+b=c+d:=by exact_mod_cast hsum
    have ha2:(a:ℤ)*b=c*d:=by exact_mod_cast he
    nlinarith [congrArg (fun t:ℤ=>t*(a:ℤ)) ha1]
  rcases mul_eq_zero.mp hroot with h|h
  · have hh:a=c:=by omega
    exact Or.inl ⟨hh,by omega⟩
  · have hh:a=d:=by omega
    exact Or.inr ⟨hh,by omega⟩
#print axioms coprime_pair_sum_den
#print axioms quadruple_coprime_pairs_rigid
end Erdos287
