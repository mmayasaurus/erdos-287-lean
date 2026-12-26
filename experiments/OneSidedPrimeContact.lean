import TerminalIntervalExceptions
import ShortPoolForcedOmission
open scoped BigOperators
namespace Erdos287

/-- If the total of a positive cofactor grid is smaller than p, its
exceptional set cannot contain p. No subset enumeration is needed. -/
theorem small_common_pool_no_exception (J:Finset ℕ) (D p:ℕ)
    (hp:0<p) (hsmall:∑ c∈J,D/c<p) :
    p∉possibleBadPrimes {p} (numeratorValues J D) := by
  classical
  intro h
  obtain ⟨_,n,hn,hpos,hpdiv⟩:=Finset.mem_filter.mp h
  obtain ⟨S,hS,rfl⟩:=Finset.mem_image.mp hn
  have hh:∑ c∈S,D/c<p:=(Finset.sum_le_sum_of_subset (Finset.mem_powerset.mp hS)).trans_lt hsmall
  exact (not_le_of_gt hh) (Nat.le_of_dvd hpos hpdiv)

/-- A passing ordinary row with a sufficiently small positive common
cofactor numerator is entirely absent. -/
theorem small_actual_row_omitted (A J:Finset ℕ) (M p D:ℕ) [Fact p.Prime]
    (hpM:p≤M) (hh:M<p*p) (hA:∀ n∈A,0<n ∧ n≤M)
    (hpool:ordinaryRowCofactors A p⊆J) (hD:0<D)
    (hdiv:∀ c∈J,c∣D) (hsmall:∑ c∈J,D/c<p)
    (hpass:(∑ n∈A,Nat.lcmUpto M/n)%p=0) :
    ∀ n∈A,¬p∣n := by
  have hp:Nat.Prime p:=Fact.out
  intro n hn hpd
  obtain ⟨j,rfl⟩:=hpd
  have he:=common_pool_retained_exception A J {p} M p D (by simp) hpM hh hA hpool hD hdiv hpass
    ⟨j,(ordinary_row_image_mem A p j hp.pos).mpr hn⟩
  exact small_common_pool_no_exception J D p hp.pos hsmall he

/-- One-sided contact: an upper-half prime itself is forced absent.
Only its successor needs a small cofactor row. This is a deterministic
reduction to a one-sided shifted-prime hypothesis, not a distribution
claim. -/
theorem one_sided_prime_contact (A:Finset ℕ) (a M p q:ℕ)
    (hp:p.Prime) (hq:q.Prime) (hpa:a≤p) (hpM:p<M) (hpHalf:M<2*p)
    (hqM:q≤M) (hqh:M<q*q) (hqd:q∣p+1)
    (ha:0<a) (hA:A⊆Finset.Icc a M) (hg:gapSafe A a M)
    (hsmall:∑ c∈Finset.Icc 1 (M/q),Nat.lcmUpto (M/q)/c<q)
    (hppass:(∑ n∈A,Nat.lcmUpto M/n)%p=0)
    (hqpass:(∑ n∈A,Nat.lcmUpto M/n)%q=0) : False := by
  have hA':∀ n∈A,0<n ∧ n≤M:=fun n hn=>⟨ha.trans_le (Finset.mem_Icc.mp (hA hn)).1,(Finset.mem_Icc.mp (hA hn)).2⟩
  have hpp:M<p*p:=by nlinarith [hp.two_le]
  letI:Fact p.Prime:=⟨hp⟩
  have hpool:ordinaryRowCofactors A p⊆({1}:Finset ℕ):=by
    intro c hc
    have hh:=ordinary_row_cofactor_bounds A M p hp hpp hA' c hc
    have hdiv:M/p≤1:=by
      by_contra! h
      have he:=Nat.mul_le_mul_left p (show 2≤M/p by omega)
      have hh:=Nat.div_mul_le_self M p
      rw [Nat.mul_comm p (M/p)] at he
      omega
    simp
    omega
  have hnotp:p∉A:=by
    intro hn
    exact (small_actual_row_omitted A {1} M p 1 hpM.le hpp hA' hpool (by decide) (by simp)
      (by simpa using hp.one_lt) hppass p hn) (dvd_refl _)
  letI:Fact q.Prime:=⟨hq⟩
  have hpoolq:ordinaryRowCofactors A q⊆Finset.Icc 1 (M/q):=by
    intro c hc
    have hh:=ordinary_row_cofactor_bounds A M q hq hqh hA' c hc
    exact Finset.mem_Icc.mpr ⟨by omega,hh.2.1⟩
  have hnotq:p+1∉A:=by
    intro hn
    exact (small_actual_row_omitted A _ M q (Nat.lcmUpto (M/q)) hqM hqh hA' hpoolq
      (Nat.lcmUpto_pos _) (fun c hc=>Finset.dvd_lcm hc) hsmall hqpass _ hn) hqd
  exact (hg.2.2 p hpa hpM).elim hnotp hnotq

#print axioms small_common_pool_no_exception
#print axioms small_actual_row_omitted
#print axioms one_sided_prime_contact
end Erdos287
