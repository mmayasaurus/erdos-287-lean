import SmoothGridFactorization
import MarkerLogBound
import Mathlib.Data.Nat.Sqrt
open scoped BigOperators
namespace Erdos287

/-- Every smooth denominator divides the product of the short
universal LCM and one factor for each prime base below sqrt(n).
The extra factors overcount harmlessly. -/
theorem smooth_core_divides_short_grid (n Y:ℕ) (hn:0<n) (hY:Y≤n) :
    (smoothSites n Y).lcm id ∣
       Nat.lcmUpto Y * ∏ p∈Nat.primesLE n.sqrt,p^Nat.log p n := by
  classical
  let P:=Nat.primesLE n.sqrt
  apply Finset.lcm_dvd
  intro a ha
  obtain ⟨haI,haS⟩:=Finset.mem_filter.mp ha
  obtain ⟨ha0,han⟩:=Finset.mem_Icc.mp haI
  have ha0':a≠0:=by omega
  have hprod:0<∏ p∈P,p^Nat.log p n:=Finset.prod_pos (fun p hp=>pow_pos (Nat.mem_primesLE.mp hp).2.pos _)
  apply (Nat.factorization_le_iff_dvd ha0' (Nat.mul_ne_zero (Nat.lcmUpto_ne_zero _) hprod.ne')).mp
  intro p
  by_cases hpf:p∈a.primeFactors
  · have hp:Nat.Prime p:=Nat.prime_of_mem_primeFactors hpf
    have hpY:=haS p hpf
    let e:=a.factorization p
    have hd:p^e∣a:=(hp.pow_dvd_iff_le_factorization ha0').2 le_rfl
    have hpn:p^e≤n:=(Nat.le_of_dvd (by omega) hd).trans han
    by_cases hps:p^e≤Y
    · have hdiv:p^e∣Nat.lcmUpto Y:=Finset.dvd_lcm (f:=id)
        (Finset.mem_Icc.mpr ⟨Nat.one_le_pow _ _ hp.pos,hps⟩)
      have hh:p^e∣Nat.lcmUpto Y*∏ q∈P,q^Nat.log q n:=dvd_mul_of_dvd_left hdiv _
      exact (hp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (Nat.lcmUpto_ne_zero _) hprod.ne')).mp hh
    · have he2:2≤e:=by
        by_contra! hh
        have he:e=0∨e=1:=by omega
        rcases he with h|h
        · simp [h] at hps
          have ht:=hp.two_le
          omega
        · simp [h] at hps
          exact (not_lt_of_ge hpY) hps
      have hsq:p^2≤n:=(Nat.pow_le_pow_right hp.pos he2).trans hpn
      have hmem:p∈P:=Nat.mem_primesLE.mpr ⟨Nat.le_sqrt'.2 hsq,hp⟩
      have hel:e≤Nat.log p n:=Nat.le_log_of_pow_le hp.one_lt hpn
      have h1:p^e∣p^Nat.log p n:=pow_dvd_pow p hel
      have h2:p^e∣∏ q∈P,q^Nat.log q n:=h1.trans (Finset.dvd_prod_of_mem _ hmem)
      exact (hp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (Nat.lcmUpto_ne_zero _) hprod.ne')).mp (dvd_mul_of_dvd_right h2 _)
  · have hzero:a.factorization p=0:=Finsupp.notMem_support_iff.mp hpf
    rw [hzero]
    exact Nat.zero_le _

/-- Product bound for the short grid independent of prime density. -/
theorem smooth_core_grid_bound (n Y:ℕ) (hn:0<n) (hY:Y≤n) :
    (smoothSites n Y).lcm id ≤ Nat.lcmUpto Y*n^n.sqrt := by
  have hdiv:=smooth_core_divides_short_grid n Y hn hY
  let P:=Nat.primesLE n.sqrt
  have hpos:0<Nat.lcmUpto Y*∏ p∈P,p^Nat.log p n:=
    Nat.mul_pos (Nat.lcmUpto_pos _) (Finset.prod_pos (fun p hp=>pow_pos (Nat.mem_primesLE.mp hp).2.pos _))
  have hprod:∏ p∈P,p^Nat.log p n≤n^P.card:=by
    rw [←Finset.prod_const]
    exact Finset.prod_le_prod (fun p hp=>Nat.pow_log_le_self p hn.ne')
  have hc:P.card≤n.sqrt:=by
    rw [show n.sqrt=(Finset.Icc 1 n.sqrt).card by simp]
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hpn,hp'⟩:=Nat.mem_primesLE.mp hp
    exact Finset.mem_Icc.mpr ⟨hp'.pos,hpn⟩
  exact (Nat.le_of_dvd hpos hdiv).trans (Nat.mul_le_mul_left _ (hprod.trans (Nat.pow_le_pow_right hn hc)))
#print axioms smooth_core_divides_short_grid
#print axioms smooth_core_grid_bound
end Erdos287
