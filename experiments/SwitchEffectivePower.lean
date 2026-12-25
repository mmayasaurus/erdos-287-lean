import HighRowContact
import Mathlib.Data.Nat.Factorization.Basic
/-! The effective power criterion for an adjacent switch is exact. -/
theorem switch_effective_power (p D w d k : ℕ) (hp : p.Prime)
    (hd : 0<d) (hw : 0<w)
    (hD : D=w*(d*(d+1))) (hk : 0<k)
    (hle : k≤D.factorization p) :
    ¬ p^k ∣ w ↔
    p^(D.factorization p-k+1) ∣ d ∨ p^(D.factorization p-k+1) ∣ d+1 := by
  have hd0 : d ≠ 0 := by omega
  have hd1 : d+1 ≠ 0 := by omega
  have hw0 : w ≠ 0 := by omega
  have hsum : D.factorization p = w.factorization p+d.factorization p+(d+1).factorization p := by
    rw [hD, Nat.factorization_mul hw0 (mul_ne_zero hd0 hd1), Nat.factorization_mul hd0 hd1]
    simp only [add_apply]
    omega
  have hcop : d.Coprime (d+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right d)
  have hv : d.factorization p=0 ∨ (d+1).factorization p=0 := by
    by_contra! hn
    have h1 : p∣d := by
      simpa using (hp.pow_dvd_iff_le_factorization hd0).mpr (show 1≤d.factorization p by omega)
    have h2 : p∣d+1 := by
      simpa using (hp.pow_dvd_iff_le_factorization hd1).mpr (show 1≤(d+1).factorization p by omega)
    have h3 := Nat.dvd_gcd h1 h2
    rw [hcop.gcd_eq_one] at h3
    exact hp.ne_one (Nat.dvd_one.mp h3)
  rw [hp.pow_dvd_iff_le_factorization hw0, hp.pow_dvd_iff_le_factorization hd0,
      hp.pow_dvd_iff_le_factorization hd1]
  omega
#print axioms switch_effective_power
theorem effective_rows_no_three (p q D M d e f u v w k l : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (hk : 0<k) (hl : 0<l)
    (hkD : k≤D.factorization p) (hlD : l≤D.factorization q)
    (hbig : M < p^(D.factorization p-k+1)*q^(D.factorization q-l+1))
    (hd : 0<d) (he : 0<e) (hf : 0<f)
    (hdb : d+1≤M) (heb : e+1≤M) (hfb : f+1≤M)
    (hu : 0<u) (hv : 0<v) (hw : 0<w)
    (hdu : D=u*(d*(d+1))) (hev : D=v*(e*(e+1))) (hfw : D=w*(f*(f+1)))
    (hpu : ¬p^k∣u) (hpv : ¬p^k∣v) (hpw : ¬p^k∣w)
    (hqu : ¬q^l∣u) (hqv : ¬q^l∣v) (hqw : ¬q^l∣w) :
    d=e ∨ d=f ∨ e=f := by
  have hc := (Nat.coprime_primes hp hq).mpr hne
  exact high_row_no_three _ _ M d e f (hc.pow _ _) hbig hd he hf hdb heb hfb
    ((switch_effective_power p D u d k hp hd hu hdu hk hkD).mp hpu)
    ((switch_effective_power q D u d l hq hd hu hdu hl hlD).mp hqu)
    ((switch_effective_power p D v e k hp he hv hev hk hkD).mp hpv)
    ((switch_effective_power q D v e l hq he hv hev hl hlD).mp hqv)
    ((switch_effective_power p D w f k hp hf hw hfw hk hkD).mp hpw)
    ((switch_effective_power q D w f l hq hf hw hfw hl hlD).mp hqw)
#print axioms effective_rows_no_three
theorem effective_rows_at_most_one (p q D M d e u v k l : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (hk : 0<k) (hl : 0<l)
    (hkD : k≤D.factorization p) (hlD : l≤D.factorization q)
    (hbig : 2*M < p^(D.factorization p-k+1)*q^(D.factorization q-l+1))
    (hd : 0<d) (he : 0<e)
    (hdb : d+1≤M) (heb : e+1≤M)
    (hu : 0<u) (hv : 0<v)
    (hdu : D=u*(d*(d+1))) (hev : D=v*(e*(e+1)))
    (hpu : ¬p^k∣u) (hpv : ¬p^k∣v)
    (hqu : ¬q^l∣u) (hqv : ¬q^l∣v) :
    d=e := by
  have hc := (Nat.coprime_primes hp hq).mpr hne
  exact high_row_at_most_one _ _ M d e (hc.pow _ _) hbig hd he hdb heb
    ((switch_effective_power p D u d k hp hd hu hdu hk hkD).mp hpu)
    ((switch_effective_power q D u d l hq hd hu hdu hl hlD).mp hqu)
    ((switch_effective_power p D v e k hp he hv hev hk hkD).mp hpv)
    ((switch_effective_power q D v e l hq he hv hev hl hlD).mp hqv)
#print axioms effective_rows_at_most_one
theorem effective_switch_no_three_rows (p q r D M d u k l m : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p≠q) (hpr : p≠r) (hqr : q≠r)
    (hk : 0<k) (hl : 0<l) (hm : 0<m)
    (hkD : k≤D.factorization p) (hlD : l≤D.factorization q) (hmD : m≤D.factorization r)
    (hpqb : M < p^(D.factorization p-k+1)*q^(D.factorization q-l+1))
    (hprb : M < p^(D.factorization p-k+1)*r^(D.factorization r-m+1))
    (hqrb : M < q^(D.factorization q-l+1)*r^(D.factorization r-m+1))
    (hd : 0<d) (hdb : d+1≤M) (hu : 0<u)
    (hdu : D=u*(d*(d+1)))
    (hpu : ¬p^k∣u) (hqu : ¬q^l∣u) (hru : ¬r^m∣u) :
    False := by
  exact no_three_high_rows_at_switch _ _ _ M d
    (((Nat.coprime_primes hp hq).mpr hpq).pow _ _)
    (((Nat.coprime_primes hp hr).mpr hpr).pow _ _)
    (((Nat.coprime_primes hq hr).mpr hqr).pow _ _)
    hpqb hprb hqrb hd hdb
    ((switch_effective_power p D u d k hp hd hu hdu hk hkD).mp hpu)
    ((switch_effective_power q D u d l hq hd hu hdu hl hlD).mp hqu)
    ((switch_effective_power r D u d m hr hd hu hdu hm hmD).mp hru)
#print axioms effective_switch_no_three_rows
