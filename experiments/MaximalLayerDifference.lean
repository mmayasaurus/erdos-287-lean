import IntrinsicGridSaturation
open scoped BigOperators
namespace Erdos287

/-- If an exact rational difference is N/C and the selected carrier
makes N nonzero modulo p, then every p-power dividing C survives in
the reduced denominator. -/
theorem prime_layer_survives (N:ℤ) (C p e:ℕ) (hC:0<C) (hp:p.Prime)
    (hpow:p^e∣C) (hn:¬(p:ℤ)∣N) :
    p^e∣((N:ℚ)/(C:ℚ)).den := by
  let x:ℚ:=(N:ℚ)/C
  have hx:x=(x.num:ℚ)/x.den:=(Rat.num_div_den x).symm
  have he:N*(x.den:ℤ)=x.num*(C:ℤ):=by
    have hq:(N:ℚ)/(C:ℚ)=(x.num:ℚ)/(x.den:ℚ):=hx
    exact_mod_cast (div_eq_div_iff (by positivity : (C:ℚ)≠0) (by positivity : (x.den:ℚ)≠0)).mp hq
  have hdiv:(p:ℤ)^e∣N*(x.den:ℤ):=by
    rw [he]
    have hd:(p:ℤ)^e∣(C:ℤ):=by exact_mod_cast hpow
    exact dvd_mul_of_dvd_right hd _
  have hprime:(p:ℤ).natAbs.Prime:=by simpa using hp
  have hcop:Nat.Coprime p N.natAbs:=hp.coprime_iff_not_dvd.mpr (by
    intro h;exact hn (Int.natCast_dvd.mpr h))
  have hnat:p^e∣N.natAbs*x.den:=by
    have h:=Int.natAbs_dvd_natAbs.mpr hdiv
    simpa [Int.natAbs_mul,Int.natAbs_pow] using h
  exact (hcop.pow_left e).dvd_of_dvd_mul_left hnat

/-- Signed differences of masks with one active carrier in the maximal
layer preserve that layer whenever the other cleared terms are multiples
of p. -/
theorem unique_active_layer_survives (C p e:ℕ) (w:ℕ→ℤ) (J:Finset ℕ) (j:ℕ)
    (hC:0<C) (hp:p.Prime) (hpow:p^e∣C) (hj:j∈J)
    (hw:¬(p:ℤ)∣w j) (ho:∀ k∈J.erase j,(p:ℤ)∣w k) :
    p^e∣((((∑ k∈J,w k):ℤ):ℚ)/(C:ℚ)).den := by
  apply prime_layer_survives _ C p e hC hp hpow
  intro h
  have ht:(p:ℤ)∣∑ k∈J.erase j,w k:=Finset.dvd_sum ho
  have he:=Finset.add_sum_erase J w hj
  have hsub:=dvd_sub h ht
  have he':(∑ k∈J,w k)-(∑ k∈J.erase j,w k)=w j:=by linarith
  rw [he'] at hsub
  exact hw hsub

#print axioms prime_layer_survives
#print axioms unique_active_layer_survives
end Erdos287
