import XingExplicitLogLogLoss
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- The relative-count estimate also gives a direct additive
defect in the maximum number of selected denominators.
This removes the need to assume a gap rule for the cardinality bound. -/
theorem xing_integral_loglog_card :
    ∃ B:ℕ,∀ M≥B,∀ a:ℕ,∀ A:Finset ℕ,
      0<a→2*a≤M→A⊆Finset.Icc a M→(∑ n∈A,(1:ℚ)/n)=1→
      (A.card:ℝ)*Real.log M+
      ((Nat.log 2 (Nat.log 2 M)-8:ℕ):ℝ)*(M:ℝ)/64≤
      ((M-a+1:ℕ):ℝ)*Real.log M := by
  obtain ⟨B,hB⟩:=xing_uniform_growing_band_conditions
  refine ⟨max B (2^256),?_⟩
  intro M hM a A ha haM hA hmass
  have hM':2^256≤M:=(le_max_right _ _).trans hM
  have hm0:0<M:=by omega
  let L:=Nat.log 2 M
  let R:=Nat.log 2 L
  let N:=R-8
  have hL:256≤L:=Nat.le_log_of_pow_le (by decide) hM'
  have hR:8≤R:=Nat.le_log_of_pow_le (by decide) (by simpa using hL)
  have h1:2^L≤M:=Nat.pow_log_le_self 2 hm0.ne'
  have hl:0<L:=by omega
  have h2:2^R≤L:=Nat.pow_log_le_self 2 hl.ne'
  have he:2^R=256*2^N:=by
    dsimp [N]
    rw [←show 8+(R-8)=R by omega,pow_add]
    norm_num
  have hlog2:(1/2:ℝ)≤Real.log 2:=by
    have h:=Real.log_le_sub_one_of_pos (x:=1/2) (by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at h
    linarith
  have hlogM:(L:ℝ)*Real.log 2≤Real.log (M:ℝ):=by
    have h:(2:ℝ)^L≤M:=by exact_mod_cast h1
    have hl:=Real.log_le_log (by positivity : 0<(2:ℝ)^L) h
    rwa [Real.log_pow] at hl
  have hsmall:(128:ℝ)*2^N≤Real.log M:=by
    have h:(256:ℝ)*2^N≤L:=by rw [he] at h2;exact_mod_cast h2
    nlinarith [mul_le_mul_of_nonneg_left hlog2 (show (0:ℝ)≤L by positivity)]
  obtain ⟨F,hF,hcount,hFactor⟩:=hB M ((le_max_left _ _).trans hM) N 1 0 a ha haM hsmall (by push_cast;positivity)
    (fun p hp _ hd=>hp.ne_one (Nat.dvd_one.mp hd))
  have hdis:Disjoint A F:=by
    apply Finset.disjoint_left.mpr
    intro n hn hf
    obtain ⟨p,e,hp,he,hh,hH,hl,hK,hdiv⟩:=hFactor n hf
    have hg:(-(∑ n∈A,(1:ℚ)/n)).den∣1:=by rw [hmass];decide
    exact xing_monotone_reserve_support ∅ A (Finset.Icc a M) ({p}:Finset ℕ) M 1 id (fun _=>e) (fun _=>8*2^N)
      (Finset.empty_subset _) hA (by simp)
      (fun n hn=>⟨ha.trans_le (Finset.mem_Icc.mp hn).1,(Finset.mem_Icc.mp hn).2⟩)
      (fun q hq=>by
        have h:q=p:=by simpa using hq
        subst q
        exact ⟨hp,he,hK,hh,hH,hl⟩) hg n hn p (by simp) hdiv
  have hc:=Finset.card_le_card (Finset.union_subset hA hF)
  rw [Finset.card_union_of_disjoint hdis,Nat.card_Icc] at hc
  have hc':(A.card:ℝ)+F.card≤((M-a+1:ℕ):ℝ):=by exact_mod_cast (show A.card+F.card≤M-a+1 by omega)
  have hlog:0≤Real.log (M:ℝ):=Real.log_nonneg (by exact_mod_cast (show 1≤M by omega))
  have hh:=mul_le_mul_of_nonneg_right hc' hlog
  change (N:ℝ)*(M:ℝ)/64≤(F.card:ℝ)*Real.log M at hcount
  change (A.card:ℝ)*Real.log M+(N:ℝ)*(M:ℝ)/64≤_
  linarith
#print axioms xing_integral_loglog_card
end
end Erdos287
