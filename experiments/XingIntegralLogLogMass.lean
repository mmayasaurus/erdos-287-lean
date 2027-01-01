import XingExplicitLogLogLoss
import HarmonicMassBracket
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section

/-- Missing high rows constrain the full reciprocal mass of an
integral pattern, not just the number of possible patterns. -/
theorem xing_integral_frozen_mass (A F:Finset ℕ) (a M H:ℕ)
    (ha:0<a) (haM:a≤M) (hA:A⊆Finset.Icc a M) (hF:F⊆Finset.Icc a M)
    (hFactor:∀ n∈F,∃ p e:ℕ,p.Prime∧0<e∧M/p^e≤H∧0<H∧7*(H:ℝ)<Real.log (p:ℝ)∧p^e∣n)
    (hm:(∑ n∈A,(1:ℚ)/n)=1):
    1+(F.card:ℝ)/M≤Real.log (M:ℝ)-Real.log (a:ℝ)+(a:ℝ)⁻¹ := by
  let U:=Finset.Icc a M
  have hD:Disjoint A F:=by
    apply Finset.disjoint_left.mpr
    intro n hn hf
    obtain ⟨p,e,hp,he,hh,hH,hl,hdiv⟩:=hFactor n hf
    have hK:¬p^e∣1:=by
      intro hd
      have hp1:p^e=1:=Nat.dvd_one.mp hd
      have hp2:2≤p^e:=hp.two_le.trans (by simpa using Nat.pow_le_pow_right hp.pos (show 1≤e by omega))
      omega
    have hg:(-(∑ n∈A,(1:ℚ)/n)).den∣1:=by rw [hm];decide
    exact xing_monotone_reserve_support ∅ A U ({p}:Finset ℕ) M 1 id (fun _=>e) (fun _=>H)
      (Finset.empty_subset _) hA (by simp)
      (fun n hn=>⟨ha.trans_le (Finset.mem_Icc.mp hn).1,(Finset.mem_Icc.mp hn).2⟩)
      (fun q hq=>by
        have h:q=p:=by simpa using hq
        subst q
        exact ⟨hp,he,hK,hh,hH,hl⟩) hg n hn p (by simp) hdiv
  have hsum:(∑ n∈A∪F,(n:ℝ)⁻¹)≤∑ n∈U,(n:ℝ)⁻¹:=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hA hF) (fun n hn _=>by positivity)
  rw [Finset.sum_union hD] at hsum
  have hmR:(∑ n∈A,(n:ℝ)⁻¹)=1:=by
    have h:=congrArg (fun q:ℚ=>(q:ℝ)) hm
    push_cast at h
    simpa [one_div] using h
  have hmass:(F.card:ℝ)/M≤∑ n∈F,(n:ℝ)⁻¹:=by
    calc
      _=∑ n∈F,(M:ℝ)⁻¹:=by simp [div_eq_mul_inv]
      _≤_:=Finset.sum_le_sum (fun n hn=>inv_anti₀
        (by exact_mod_cast ha.trans_le (Finset.mem_Icc.mp (hF hn)).1)
        (by exact_mod_cast (Finset.mem_Icc.mp (hF hn)).2))
  have hupper:=full_interval_log_upper a M ha haM
  linarith

/-- The uniform growing frozen set gives a log-log improvement
to the lower endpoint-ratio bound for every exact sum-one pattern.
No gap assumption is needed for this direction. -/
theorem xing_integral_loglog_mass :
    ∃ B:ℕ,∀ M≥B,∀ a:ℕ,∀ A:Finset ℕ,
      0<a→2*a≤M→A⊆Finset.Icc a M→(∑ n∈A,(1:ℚ)/n)=1→
      1+((Nat.log 2 (Nat.log 2 M)-8:ℕ):ℝ)/(64*Real.log M)≤
        Real.log (M:ℝ)-Real.log (a:ℝ)+(a:ℝ)⁻¹ := by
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
  have hn: N=Nat.log 2 (Nat.log 2 M)-8:=rfl
  have hpen:(N:ℝ)/(64*Real.log M)≤(F.card:ℝ)/M:=by
    have hlog:0<Real.log (M:ℝ):=Real.log_pos (by exact_mod_cast (show 1<M by omega))
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith
  have h:=xing_integral_frozen_mass A F a M (8*2^N) ha (by omega) hA hF (fun n hn=>by
    obtain ⟨p,e,hp,he,hh,h0,hl,_,hd⟩:=hFactor n hn
    exact ⟨p,e,hp,he,hh,h0,hl,hd⟩) hmass
  rw [←hn]
  linarith
#print axioms xing_integral_frozen_mass
#print axioms xing_integral_loglog_mass
end
end Erdos287
