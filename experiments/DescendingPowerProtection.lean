import PowerLayerNormalization
import HighPrimeDisjoint
open scoped BigOperators
namespace Erdos287

/-- A later denominator whose prime-power factors are all at most
P cannot disturb any earlier prime-power digit. The cofactor need
not be coprime to all other primes. -/
theorem descending_power_protection (D d q e h:ℕ) (hq:q.Prime)
    (hD:D≠0) (hd:0<d) (hdD:d∣D)
    (he:D.factorization q=e) (hqh:d.factorization q≤h) :
    q^(e-h)∣D/d := by
  have hdiv0:D/d≠0:=(Nat.div_pos (Nat.le_of_dvd hD.bot_lt hdD) hd).ne'
  apply (hq.pow_dvd_iff_le_factorization hdiv0).2
  rw [Nat.factorization_div hdD,Finsupp.tsub_apply,he]
  omega

/-- Above the square-root barrier, cross-prime carry protection
is automatic. A larger power of another prime cannot divide
the cofactor of a current denominator. -/
theorem upper_power_auto_protect (M D p j c q e h:ℕ)
    (hp:p.Prime) (hq:q.Prime) (hpq:p≠q)
    (hP:M≤p^j*p^j) (hc:0<c) (hn:p^j*c≤M)
    (hD:D≠0) (hdD:p^j*c∣D) (he:D.factorization q=e)
    (hnext:p^j<q^(h+1)) :
    q^(e-h)∣D/(p^j*c) := by
  have hpos:0<p^j:=pow_pos hp.pos _
  have hcle:c≤p^j := Nat.le_of_mul_le_mul_left (hn.trans hP) hpos
  have hcop : (p^j).Coprime q := ((Nat.coprime_primes hp hq).mpr hpq).pow_left _
  have hval : (p^j*c).factorization q≤h := by
    by_contra! hgt
    have hdiv:q^(h+1)∣p^j*c:= (hq.pow_dvd_iff_le_factorization (Nat.mul_pos hpos hc).ne').2 (by omega)
    have hcop' : (q^(h+1)).Coprime (p^j) := hcop.symm.pow_left _
    have hdivc:=hcop'.dvd_of_dvd_mul_left hdiv
    have hh:=Nat.le_of_dvd hc hdivc
    omega
  exact descending_power_protection D (p^j*c) q e h hq hD (Nat.mul_pos hpos hc) hdD he hval

/-- Preserve all previous upper-half rows jointly when deleting
a subset of one valuation layer. -/
theorem upper_layer_preserves_sum (M D p j:ℕ) (Q:Finset ℕ) (e h:ℕ→ℕ)
    (hp:p.Prime) (hP:M≤p^j*p^j) (C:Finset ℕ)
    (hD:D≠0)
    (hC:∀ c∈C,0<c ∧ p^j*c≤M ∧ p^j*c∣D)
    (hQ:∀ q∈Q,q.Prime ∧ p≠q ∧ D.factorization q=e q ∧ p^j<q^(h q+1)) :
    ∀ q∈Q,q^(e q-h q)∣∑ c∈C,D/(p^j*c) := by
  intro q hq
  apply Finset.dvd_sum
  intro c hc
  obtain ⟨hq',hne,he,hnext⟩:=hQ q hq
  obtain ⟨hc0,hcM,hdiv⟩:=hC c hc
  exact upper_power_auto_protect M D p j c q (e q) (h q) hp hq' hne hP hc0 hcM hD hdiv he hnext
#print axioms descending_power_protection
#print axioms upper_power_auto_protect
#print axioms upper_layer_preserves_sum
end Erdos287
