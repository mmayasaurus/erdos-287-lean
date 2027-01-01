import XingMonotoneDoubleTripleCombined
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Combine the prime double and triple bands. For sufficiently
large endpoints, the lost reserve mass is at least 1/(8 log M),
rather than 1/(12 log M) from the double band alone. -/
theorem xing_double_triple_density :
    ∃ B:ℕ,∀ M≥B,∀ K Y a:ℕ,∀ A T P:Finset ℕ,
      0<a→3*a≤2*M→4*Y≤M→
      A⊆Finset.Icc a M→T⊆Finset.Icc a M→P⊆Finset.Icc a M→Disjoint A T→T⊆P→
      (∀ p:ℕ,p.Prime→Y<p→¬p∣K)→
      (∀ p:ℕ,p.Prime→M<3*p→2*p≤M→2*p∈P)→
      (∀ p:ℕ,p.Prime→M<4*p→3*p≤M→3*p∈P)→
      (-(∑ n∈T,(1:ℚ)/n)).den∣K→
      ((∑ n∈T,(1:ℚ)/n):ℝ)+1/(8*Real.log M)≤((∑ n∈P,(1:ℚ)/n):ℝ) := by
  obtain ⟨B,hB⟩:=eventually_prime_count_band (1/3) (1/2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C,hC⟩:=eventually_prime_count_band (1/4) (1/3) (by norm_num) (by norm_num) (by norm_num)
  have hlogevent:∀ᶠ M:ℕ in Filter.atTop,(28:ℝ)<Real.log ((1/4:ℝ)*(M:ℝ)):=by
    have ht:Filter.Tendsto (fun M:ℕ=>Real.log ((1/4:ℝ)*(M:ℝ))) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    exact ht.eventually (Filter.eventually_gt_atTop _)
  obtain ⟨L,hL⟩:=Filter.eventually_atTop.mp hlogevent
  refine ⟨max (max (max B C) L) 16,?_⟩
  intro M hM K Y a A T P ha haM hYM hA hT hP hd hpool hK hdouble htriple hg
  have hM16:16≤M:=(le_max_right _ _).trans hM
  have hMb:B≤M:=(le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hM))
  have hMc:C≤M:=(le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hM))
  have hMl:L≤M:=(le_max_right _ _).trans ((le_max_left _ _).trans hM)
  obtain ⟨Q,hq,hQ⟩:=hB M hMb
  obtain ⟨R,hr,hR⟩:=hC M hMc
  have hMpos:(0:ℝ)<M:=by positivity
  have hlog:0<Real.log (M:ℝ):=Real.log_pos (by exact_mod_cast (show 1<M by omega))
  have hcommon (p:ℕ) (hp:p.Prime) (hl:(1/4:ℝ)*M<p):
      3<p∧¬p∣K∧M/p≤4∧0<(4:ℕ)∧7*(4:ℝ)<Real.log (p:ℝ):=by
    have hl':M<4*p:=by exact_mod_cast (show (M:ℝ)<4*(p:ℝ) by linarith)
    have hY:Y<p:=by omega
    have hlogp:28<Real.log (p:ℝ):=(hL M hMl).trans (Real.log_lt_log (by positivity) hl)
    exact ⟨by omega,hK p hp hY,((Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [Nat.mul_comm] using hl')).le,by decide,by norm_num;exact hlogp⟩
  have hq':∀ p∈Q,p.Prime∧3<p∧¬p∣K∧M/p≤4∧0<(4:ℕ)∧7*(4:ℝ)<Real.log (p:ℝ)∧2*p∈P:=by
    intro p hp
    obtain ⟨hpr,hl,hu⟩:=hQ p hp
    obtain ⟨h3,hk,hh,h0,hz⟩:=hcommon p hpr (by linarith)
    have hl':M<3*p:=by exact_mod_cast (show (M:ℝ)<3*(p:ℝ) by linarith)
    have hu':2*p≤M:=by exact_mod_cast (show 2*(p:ℝ)≤(M:ℝ) by linarith)
    exact ⟨hpr,h3,hk,hh,h0,hz,hdouble p hpr hl' hu'⟩
  have hr':∀ p∈R,p.Prime∧3<p∧¬p∣K∧M/p≤4∧0<(4:ℕ)∧7*(4:ℝ)<Real.log (p:ℝ)∧3*p∈P:=by
    intro p hp
    obtain ⟨hpr,hl,hu⟩:=hR p hp
    obtain ⟨h3,hk,hh,h0,hz⟩:=hcommon p hpr hl
    have hl':M<4*p:=by exact_mod_cast (show (M:ℝ)<4*(p:ℝ) by linarith)
    have hu':3*p≤M:=by exact_mod_cast (show 3*(p:ℝ)≤(M:ℝ) by linarith)
    exact ⟨hpr,h3,hk,hh,h0,hz,htriple p hpr hl' hu'⟩
  have hm:=xing_double_triple_combined A T (Finset.Icc a M) P Q R M K 4 hA hT hd hpool hP
    (fun n hn=>⟨ha.trans_le (Finset.mem_Icc.mp hn).1,(Finset.mem_Icc.mp hn).2⟩) hq' hr' hg
  have hcap:((∑ n∈T,(1:ℚ)/n):ℝ)+((Q.card:ℝ)+R.card)/M≤((∑ n∈P,(1:ℚ)/n):ℝ):=by
    have hh:=(Rat.cast_le (K:=ℝ)).mpr hm
    push_cast at hh ⊢
    exact hh
  have hpen:1/(8*Real.log M)≤((Q.card:ℝ)+R.card)/M:=by
    apply (div_le_div_iff₀ (by positivity : (0:ℝ)<8*Real.log M) hMpos).mpr
    norm_num at hq hr
    nlinarith
  linarith
#print axioms xing_double_triple_density
end
end Erdos287
