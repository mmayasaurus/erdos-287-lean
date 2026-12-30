import CompactTrimNeighborBudget
import CompactPrimeDeepCofactor
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

/-- A multiplier tagged by a prime greater than every tracked base
does not touch another prime's sufficiently high trimmed valuation.
For its own base the valuation is exactly j. -/
theorem tagged_trim_avoid (A B p j k t:ℕ) (I:Finset ℕ) (R:ℕ→ℕ) (hp:p.Prime) (h3:3≤p)
    (ht:t.Prime) (htP:∀ q∈I,q<t) (hk:k∈deepBase p) (htp:p<t)
    (hP:∀ q∈I,q.Prime∧R q≤Nat.log q B)
    (hj:j≤Nat.log p B-R p)
    (hhigh:∀ q∈I,max p 8<q^(Nat.log q B-R q+1)):
    p^j*k*t∉I.biUnion (fun q=>multiTopTrim A B q (R q)) := by
  intro hd
  obtain ⟨q,hq,h⟩:=Finset.mem_biUnion.mp hd
  obtain ⟨hq',hRq⟩:=hP q hq
  have hdiv:q^(Nat.log q B-R q+1)∣p^j*k*t:=(Finset.mem_filter.mp h).2
  have hkt:=deepBase_props p hp h3 k hk
  have hnt:¬q∣t:=fun hh=>ne_of_lt (htP q hq) ((Nat.prime_dvd_prime_iff_eq hq' ht).mp hh)
  have hvalT:t.factorization q=0:=Nat.factorization_eq_zero_of_not_dvd hnt
  have he:0<Nat.log q B-R q+1:=by omega
  have hp0:0<p^j:=pow_pos hp.pos _
  have hval:(p^j*k*t).factorization q=(p^j).factorization q+k.factorization q:=by
    rw [Nat.factorization_mul (Nat.mul_ne_zero hp0.ne' hkt.2.1.ne') ht.ne_zero,Finsupp.add_apply,hvalT,add_zero,
      Nat.factorization_mul hp0.ne' hkt.2.1.ne',Finsupp.add_apply]
  have hbound:Nat.log q B-R q+1≤(p^j*k*t).factorization q:=
    (hq'.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (Nat.mul_ne_zero hp0.ne' hkt.2.1.ne') ht.ne_zero)).mp hdiv
  rw [hval] at hbound
  by_cases heq:p=q
  · subst q
    have hknd:¬p∣k:=hkt.2.2.2 p hp le_rfl
    rw [Nat.factorization_pow_self hp,Nat.factorization_eq_zero_of_not_dvd hknd,add_zero] at hbound
    omega
  · have hnd:¬q∣p^j:=fun h=>heq ((Nat.prime_dvd_prime_iff_eq hq' hp).mp (hq'.dvd_of_dvd_pow h)).symm
    rw [Nat.factorization_eq_zero_of_not_dvd hnd,zero_add] at hbound
    have hkd:q^(Nat.log q B-R q+1)∣k:=(hq'.pow_dvd_iff_le_factorization hkt.2.1.ne').mpr hbound
    have :=Nat.le_of_dvd hkt.2.1 hkd
    have :=hhigh q hq
    omega
#print axioms tagged_trim_avoid
end Erdos287.FreeLayerLift
