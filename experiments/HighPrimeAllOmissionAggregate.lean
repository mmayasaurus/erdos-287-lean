import HighPrimeOmissionAggregate
import PolylogShortRowAggregate
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 1500000
/-- The good/short split exhausts all high ordinary primes once
the cutoff is above the square-root scale. The small-modulus case
cannot occur for these primes; proper powers are handled separately. -/
theorem eventual_high_prime_all_aggregate (R:ℕ) (hR:0<R):
    ∀ᶠ n:ℕ in atTop,∀ M B a:ℕ,
      0<M→B≤M→M≤B*B→2^(n/2)≤B→n=Nat.log 2 M→
      ∀ A P:Finset ℕ,A⊆Finset.Icc a M→compactGapSafe A a M→
      (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d)→
      (∀ S⊆Finset.Icc a M,compactGapSafe S a M→
        (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈S,Nat.lcmUpto M/d)→S.card≤A.card)→
      (∀ p∈P,p.Prime∧B<p∧p≤M)→
      (R:ℝ)*((P.biUnion (fun p=>(Finset.Icc a M\A).filter (fun d=>p∣d∧0<d))).card:ℝ)≤M := by
  obtain ⟨t,ht,hgood⟩:=eventual_high_prime_good_aggregate (2*R) (by omega)
  filter_upwards [hgood,eventual_polylog_short_prime_budget (2*R) 4 t (by omega),
    eventual_polylog_below_dyadic_fraction 2 t 2 (by decide),eventually_ge_atTop (8:ℕ)] with n hgood hshort hpow hn8
  intro M B a hM hB hBsq hBlo hlog A P hA hg hpass hmax hP
  have hMhi:M<2^(n+1):=by rw [hlog];exact Nat.lt_pow_succ_log_self (by decide) _
  let F:=fun p=>(Finset.Icc a M\A).filter (fun d=>p∣d∧0<d)
  let G:=P.filter (fun p=>4*n^t≤M/p)
  let S:=P\G
  have hlogp:∀ p∈P,Real.log (2*(p:ℝ))≤n:=by
    intro p hp
    have hpr:=(hP p hp).1
    have hpM:(p:ℝ)≤M:=by exact_mod_cast (hP p hp).2.2
    have hMhiR:(M:ℝ)≤(2:ℝ)^(n+1):=by exact_mod_cast hMhi.le
    have h1:=Real.log_le_log (mul_pos (by norm_num) (by exact_mod_cast hpr.pos):0<2*(p:ℝ)) (mul_le_mul_of_nonneg_left (hpM.trans hMhiR) (show 0≤(2:ℝ) by norm_num))
    rw [←pow_succ',Real.log_pow,Nat.cast_succ,Nat.cast_succ] at h1
    have hlog2:Real.log 2≤3/4:=by
      exact Real.log_two_lt_d9.le.trans (by norm_num)
    have hnR:(8:ℝ)≤n:=by exact_mod_cast hn8
    nlinarith [mul_le_mul_of_nonneg_left hlog2 (show 0≤(n:ℝ)+1+1 by positivity)]
  have hG:=hgood M B a hB hBsq hBlo hMhi A G hA hg hpass hmax (fun p hp=>by
    obtain ⟨hpP,hph⟩:=Finset.mem_filter.mp hp
    exact ⟨(hP p hpP).1,(hP p hpP).2.1,(hP p hpP).2.2,hph,hpow.trans (hBlo.trans (hP p hpP).2.1.le),hlogp p hpP⟩)
  have hS:=hshort S M hM hlog (fun p hp=>by
    obtain ⟨hpP,hnG⟩:=Finset.mem_sdiff.mp hp
    refine ⟨(hP p hpP).1,(hP p hpP).2.2,?_⟩
    by_contra! hh
    exact hnG (Finset.mem_filter.mpr ⟨hpP,hh⟩))
  have hlocal:∀ p∈S,(F p).card≤M/p:=by
    intro p hp
    have hh:=multiple_count_Icc M p (hP p (Finset.mem_sdiff.mp hp).1).1.pos
    rw [←hh]
    apply Finset.card_le_card
    intro d hd
    obtain ⟨hdH,hdiv,hd0⟩:=Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd0,(Finset.mem_Icc.mp (Finset.mem_sdiff.mp hdH).1).2⟩,hdiv⟩
  have hcnt:((S.biUnion F).card:ℝ)≤∑ p∈S,((M/p:ℕ):ℝ):=by
    exact_mod_cast (Finset.card_biUnion_le.trans (Finset.sum_le_sum hlocal))
  have hsplit:P.biUnion F=(G.biUnion F)∪(S.biUnion F):=by
    ext d
    simp only [Finset.mem_biUnion,Finset.mem_union]
    constructor
    · rintro ⟨p,hp,hd⟩
      by_cases h:p∈G
      · exact Or.inl ⟨p,h,hd⟩
      · exact Or.inr ⟨p,Finset.mem_sdiff.mpr ⟨hp,h⟩,hd⟩
    · rintro (⟨p,hp,hd⟩|⟨p,hp,hd⟩)
      · exact ⟨p,(Finset.mem_filter.mp hp).1,hd⟩
      · exact ⟨p,(Finset.mem_sdiff.mp hp).1,hd⟩
  have htotal:((P.biUnion F).card:ℝ)≤((G.biUnion F).card:ℝ)+((S.biUnion F).card:ℝ):=by
    rw [hsplit];exact_mod_cast Finset.card_union_le (G.biUnion F) (S.biUnion F)
  norm_num [F] at hG ⊢
  push_cast at hG hS
  nlinarith only [hG,hS,mul_le_mul_of_nonneg_left hcnt (show 0≤2*(R:ℝ) by positivity),mul_le_mul_of_nonneg_left htotal (show 0≤(R:ℝ) by positivity)]
#print axioms eventual_high_prime_all_aggregate
end Erdos287
