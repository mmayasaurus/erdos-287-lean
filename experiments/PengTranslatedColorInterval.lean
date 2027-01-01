import PengSparseColorMass
open scoped BigOperators
namespace Erdos287
/-- Dyadic color capacity is bounded by interval length, not
absolute height, for an actual translated interval. A valuation-c
class occupies only one residue modulo 2^(c+1). -/
theorem peng_translated_color_spacing (u a b c:ℕ) (hu:0<u)
    (hva:(u+a).factorization 2=c) (hvb:(u+b).factorization 2=c)
    (hab:a<b):2^(c+1)∣b-a := by
  have ha:0<u+a:=by omega
  have hb:0<u+b:=by omega
  have hpa:2^c∣u+a:=(Nat.prime_two.pow_dvd_iff_le_factorization ha.ne').mpr (by omega)
  have hpb:2^c∣u+b:=(Nat.prime_two.pow_dvd_iff_le_factorization hb.ne').mpr (by omega)
  obtain ⟨x,hx⟩:=hpa
  obtain ⟨y,hy⟩:=hpb
  have hnx:¬2∣x:=by
    intro h
    have hd:2^(c+1)∣u+a:=by rw [hx,Nat.pow_succ];exact Nat.mul_dvd_mul_left _ h
    have hbad:=(Nat.prime_two.pow_dvd_iff_le_factorization ha.ne').mp hd
    omega
  have hny:¬2∣y:=by
    intro h
    have hd:2^(c+1)∣u+b:=by rw [hy,Nat.pow_succ];exact Nat.mul_dvd_mul_left _ h
    have hbad:=(Nat.prime_two.pow_dvd_iff_le_factorization hb.ne').mp hd
    omega
  have hxy:x<y:=by
    have hh:u+a<u+b:=by omega
    rw [hx,hy] at hh
    exact Nat.lt_of_mul_lt_mul_left hh
  have hdiff:2∣y-x:=by
    rw [Nat.dvd_iff_mod_eq_zero] at hnx hny ⊢
    omega
  have he:b-a=(u+b)-(u+a):=by omega
  rw [he,hx,hy,←Nat.mul_sub_left_distrib,Nat.pow_succ]
  exact Nat.mul_dvd_mul_left _ hdiff
#print axioms peng_translated_color_spacing
end Erdos287
