import ActualWideRowOmission
import HighPrimeBandUpper
import HighQuotientZeroFreeActual
import ProperPowerDyadicTail
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 1500000
/-- Uniform aggregate bound over high ordinary primes for which
the height and precision assumptions hold: sum of row capacities
is bounded using the dyadic prime reciprocal estimate. -/
theorem eventual_high_prime_good_aggregate (R:ℕ) (hR:0<R):
    ∃ t:ℕ,6≤t ∧ ∀ᶠ n:ℕ in atTop,∀ M B a:ℕ,
      B≤M→M≤B*B→2^(n/2)≤B→M<2^(n+1)→
      ∀ A P:Finset ℕ,A⊆Finset.Icc a M→compactGapSafe A a M→
      (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d)→
      (∀ S⊆Finset.Icc a M,compactGapSafe S a M→
        (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈S,Nat.lcmUpto M/d)→S.card≤A.card)→
      (∀ p∈P,p.Prime∧B<p∧p≤M∧4*n^t≤M/p∧2*n^t≤p∧Real.log (2*(p:ℝ))≤n)→
      (R:ℝ)*((P.biUnion (fun p=>(Finset.Icc a M\A).filter (fun d=>p∣d∧0<d))).card:ℝ)≤M := by
  obtain ⟨t,ht,hrow⟩:=eventual_full_high_row_omission (32*R) (by positivity)
  refine ⟨t,ht,?_⟩
  obtain ⟨N,hN⟩:=eventually_atTop.mp eventual_prime_count_upper
  filter_upwards [hrow,eventually_ge_atTop (max (2*N+2) 4)] with n hrow hn
  intro M B a hB hBsq hBlo hMhi A P hA hg hpass hmax hP
  let F:=fun p=>(Finset.Icc a M\A).filter (fun d=>p∣d∧0<d)
  have hn4:4≤n:=(le_max_right _ _).trans hn
  have hNn:N≤n/2+1:=by have hh:2*N+2≤n:=(le_max_left _ _).trans hn;omega
  have hnp:n/2+1≤2^(n/2+1):=by
    generalize n/2+1=m
    induction m with
    | zero=>simp
    | succ m ih=>
      rw [pow_succ]
      have hh:0<2^m:=by positivity
      omega
  have hprime:∑ p∈P,(1:ℝ)/p≤32:=by
    have hh:=dyadic_high_prime_band_upper (n/2) n N (by omega) (hNn.trans hnp) hN P
      (fun p hp=>⟨(hP p hp).1,hBlo.trans_lt (hP p hp).2.1,(hP p hp).2.2.1.trans hMhi.le⟩)
    refine hh.trans ?_
    have hhalf:0<((n/2:ℕ):ℝ):=by exact_mod_cast (show 0<n/2 by omega)
    have hbound:n+1-n/2≤4*(n/2):=by omega
    have hb:((n+1-n/2:ℕ):ℝ)≤4*((n/2:ℕ):ℝ):=by exact_mod_cast hbound
    calc
      _≤(4*((n/2:ℕ):ℝ))*(8/((n/2:ℕ):ℝ)):=mul_le_mul_of_nonneg_right hb (by positivity)
      _=32:=by field_simp;ring
  have hlocal:∀ p∈P, (32*(R:ℝ))*(F p).card≤(M:ℝ)/p:=by
    intro p hp
    obtain ⟨hpr,hbp,hpm,hh,hq,hlog⟩:=hP p hp
    have hlogB:Nat.log p B=0:=Nat.log_of_lt hbp
    have hlogM:Nat.log p M=1:=by
      apply Nat.log_eq_of_pow_le_of_lt_pow (by simpa using hpm)
      rw [pow_two]
      have h:=Nat.mul_lt_mul_of_pos_right hbp hpr.pos
      have hh:=Nat.mul_le_mul_left B hbp.le
      omega
    have hF:F p=(Finset.Icc a M\A).filter (fun d=>p^1∣d∧(d/p^1).Coprime p∧0<d):=by
      ext d
      simp only [F,Finset.mem_filter,pow_one]
      constructor
      · rintro ⟨hd,hdiv,hd0⟩
        have hdM: d≤M:=(Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1).2
        have hcop:(d/p).Coprime p:=by
          apply (hpr.coprime_iff_not_dvd.mpr _).symm
          intro hbad
          have hpd:p*p∣d:=by
            obtain ⟨k,hk⟩:=hbad
            refine ⟨k,?_⟩
            have he:=Nat.div_mul_cancel hdiv
            rw [hk] at he
            nlinarith only [he]
          have h:=Nat.le_of_dvd hd0 hpd
          have h1:=Nat.mul_lt_mul_of_pos_right hbp hpr.pos
          have h2:=Nat.mul_le_mul_left B hbp.le
          omega
        exact ⟨hd,hdiv,hcop,hd0⟩
      · rintro ⟨hd,hdiv,_,hd0⟩;exact ⟨hd,hdiv,hd0⟩
    rw [hF]
    have hh':4*n^t≤M/p^1:=by simpa using hh
    have hq':2*n^t≤p^(Nat.log p M-Nat.log p B):=by simpa [hlogM,hlogB] using hq
    have hlog':Real.log (2*((p^(Nat.log p M-Nat.log p B):ℕ):ℝ))≤n:=by simpa [hlogM,hlogB] using hlog
    have h:=hrow M B a p 1 hB hBsq hpr (by simpa using hbp) (by omega) hh' hq' hlog' A hA hg hpass hmax
    simpa using h
  have hcnt:((P.biUnion F).card:ℝ)≤∑ p∈P,((F p).card:ℝ):=by exact_mod_cast Finset.card_biUnion_le
  have hs:=Finset.sum_le_sum hlocal
  rw [←Finset.mul_sum] at hs
  have he:(∑ p∈P,(M:ℝ)/p)=(M:ℝ)*∑ p∈P,(1:ℝ)/p:=by rw [Finset.mul_sum];simp [div_eq_mul_inv]
  rw [he] at hs
  nlinarith only [mul_le_mul_of_nonneg_left hcnt (show 0≤32*(R:ℝ) by positivity),hs,mul_le_mul_of_nonneg_left hprime (show 0≤(M:ℝ) by positivity)]
#print axioms eventual_high_prime_good_aggregate
end Erdos287
