import ThresholdLCMDivisor
import PrimeDyadicReciprocalMass
open Filter
open scoped Topology BigOperators
namespace Erdos287
theorem high_half_prime_absent (A:Finset ℕ) (M B p:ℕ)
    (hB:B≤M) (hp:p.Prime) (hpB:B<p) (hpM:M<2*p) (hpM':p≤M)
    (hA:∀ x∈A,0<x∧x≤M)
    (hpass:Nat.lcmUpto M/Nat.lcmUpto B∣∑ x∈A,Nat.lcmUpto M/x):p∉A := by
  have hlog:Nat.log p M=1:=by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · simpa using hpM'
    · have h2:2*p≤p^2:=by nlinarith only [Nat.mul_le_mul_right p hp.two_le]
      simpa using hpM.trans_le h2
  have hlogB:Nat.log p B=0:=Nat.log_eq_zero_iff.mpr (Or.inl hpB)
  have hD:p∣Nat.lcmUpto M/Nat.lcmUpto B:=by
    apply (hp.dvd_iff_one_le_factorization (threshold_lcm_divisor_pos M B hB).ne').mpr
    rw [threshold_lcm_divisor_val M B p hB hp,hlog,hlogB]
  intro hmem
  have hother:p∣∑ x∈A.erase p,Nat.lcmUpto M/x:=by
    apply Finset.dvd_sum
    intro x hx
    obtain ⟨hne,hxA⟩:=Finset.mem_erase.mp hx
    have hx0:=hA x hxA
    have hnd:¬p∣x:=by
      intro h
      obtain ⟨k,hk⟩:=h
      have hk0:0<k:=by
        by_contra! hh
        have he:k=0:=by omega
        rw [he,mul_zero] at hk
        omega
      have hk1:k=1:=by
        by_contra! hh
        have ht:2*p≤p*k:=by
          have :=Nat.mul_le_mul_left p (show 2≤k by omega)
          omega
        rw [←hk] at ht
        omega
      exact hne (by simpa [hk1] using hk)
    have hz:x.factorization p=0:=Nat.factorization_eq_zero_of_not_dvd hnd
    have hd:=protected_lcm_weight_dvd M p x 0 hp (hA x hxA) hz.le
    simpa [hlog] using hd
  have ht:p∣∑ x∈A,Nat.lcmUpto M/x:=hD.trans hpass
  have he:∑ x∈A.erase p,Nat.lcmUpto M/x + Nat.lcmUpto M/p=∑ x∈A,Nat.lcmUpto M/x:=Finset.sum_erase_add A _ hmem
  have hd:p∣Nat.lcmUpto M/p:=by
    rw [←he] at ht
    have hsub:=Nat.dvd_sub ht hother
    simpa using hsub
  have hv:=protected_lcm_weight_val M p p hp ⟨hp.pos,hpM'⟩
  rw [hp.factorization_self,hlog] at hv
  have hpos:0<Nat.lcmUpto M/p:=Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos M) (Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hp.pos,hpM'⟩))) hp.pos
  have hh:1≤(Nat.lcmUpto M/p).factorization p:=(hp.dvd_iff_one_le_factorization hpos.ne').mp hd
  omega

theorem high_half_prime_hole_count (A:Finset ℕ) (a M B:ℕ)
    (ha:a≤M/2) (hB:B≤M/2)
    (hA:∀ x∈A,0<x∧x≤M)
    (hpass:Nat.lcmUpto M/Nat.lcmUpto B∣∑ x∈A,Nat.lcmUpto M/x):
    (halfPrimePool M).card≤(Finset.Icc a M\A).card := by
  apply Finset.card_le_card
  intro p hp
  obtain ⟨h1,h2⟩:=Finset.mem_sdiff.mp hp
  obtain ⟨hpm,hpP⟩:=Nat.mem_primesLE.mp h1
  have hlow:M/2<p:=by
    by_contra! h
    exact h2 (Nat.mem_primesLE.mpr ⟨h,hpP⟩)
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨ha.trans hlow.le,hpm⟩,
    high_half_prime_absent A M B p (hB.trans (Nat.div_le_self _ _)) hpP (hB.trans_lt hlow) (by omega) hpm hA hpass⟩
#print axioms high_half_prime_absent
#print axioms high_half_prime_hole_count
end Erdos287
namespace Erdos287
open Filter
open scoped Topology
theorem eventual_high_half_prime_hole_bound :
    ∀ᶠ M:ℕ in atTop,∀ a B:ℕ,∀ A:Finset ℕ,
    a≤M/2→B≤M/2→(∀ x∈A,0<x∧x≤M)→
    Nat.lcmUpto M/Nat.lcmUpto B∣∑ x∈A,Nat.lcmUpto M/x→
    (1/5:ℝ)*((M:ℝ)/Real.log M)≤((Finset.Icc a M\A).card:ℝ) := by
  have hstd:∀ᶠ M:ℕ in atTop, (1/5:ℝ)*((M:ℝ)/Real.log M)≤((Nat.primeCounting M:ℝ)-(Nat.primeCounting (M/2):ℝ)):=eventually_prime_half_interval_log_count
  filter_upwards [hstd] with M hcount
  intro a B A ha hB hA hpass
  have hc:=high_half_prime_hole_count A a M B ha hB hA hpass
  have hcard:(1/5:ℝ)*((M:ℝ)/Real.log M)≤((halfPrimePool M).card:ℝ):=by
    rw [halfPrimePool_card,Nat.cast_sub (Nat.monotone_primeCounting (Nat.div_le_self _ _))]
    exact hcount
  exact hcard.trans (by exact_mod_cast hc)
#print axioms eventual_high_half_prime_hole_bound
end Erdos287
