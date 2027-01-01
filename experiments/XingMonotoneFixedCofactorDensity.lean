import XingMonotoneCofactorBand
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Any fixed cofactor j with a matching prime band yields a
quantitative monotone reserve loss. Ordinary PNT supplies the band;
the grid and physical pool inclusion are still explicit. -/
theorem xing_monotone_fixed_cofactor_density (j H:ℕ) (a₀ b₀:ℝ)
    (hj:0<j) (hH:0<H) (ha₀:0<a₀) (hab:a₀<b₀)
    (hb₀:b₀≤1) (hheight:1/(H:ℝ)≤a₀) (hupper:(j:ℝ)*b₀≤1):
    ∃ B:ℕ,∀ M≥B,∀ K Y a:ℕ,∀ A T P:Finset ℕ,
      0<a→(a:ℝ)≤(j:ℝ)*a₀*M→(Y:ℝ)≤a₀*M→
      A⊆Finset.Icc a M→T⊆Finset.Icc a M→P⊆Finset.Icc a M→Disjoint A T→T⊆P→
      (∀ p:ℕ,p.Prime→Y<p→¬p∣K)→
      (∀ p:ℕ,p.Prime→a₀*M<p→(p:ℝ)≤b₀*M→j*p∈P)→
      (-(∑ n∈T,(1:ℚ)/n)).den∣K→
      ((∑ n∈T,(1:ℚ)/n):ℝ)+(b₀-a₀)/(2*Real.log M)≤((∑ n∈P,(1:ℚ)/n):ℝ) := by
  obtain ⟨B,hB⟩:=eventually_prime_count_band a₀ b₀ ha₀ hab hb₀
  have hlogevent:∀ᶠ M:ℕ in Filter.atTop,7*(H:ℝ)<Real.log (a₀*(M:ℝ)):=by
    have htop: Filter.Tendsto (fun M:ℕ => Real.log (a₀*(M:ℝ))) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop.const_mul_atTop ha₀))
    exact htop.eventually (Filter.eventually_gt_atTop _)
  obtain ⟨L,hL⟩:=Filter.eventually_atTop.mp hlogevent
  refine ⟨max (max B L) 2,?_⟩
  intro M hM K Y a A T P ha hageo hYscale hA hT hP hd hpool hK hband hg
  have hMb:B≤M:=(le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hMl:L≤M:=(le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hM2:2≤M:=(le_max_right _ _).trans hM
  have hMpos:(0:ℝ)<M:=by positivity
  have hlog:0<Real.log (M:ℝ):=Real.log_pos (by exact_mod_cast (show 1<M by omega))
  obtain ⟨Q,hcount,hQ⟩:=hB M hMb
  have hcond:∀ p∈Q,p.Prime∧¬p∣K∧M/p≤H∧0<H∧7*(H:ℝ)<Real.log (p:ℝ)∧j*p∈P:=by
    intro p hp
    obtain ⟨hpr,hl,hu⟩:=hQ p hp
    have hY:Y<p:=by exact_mod_cast (hYscale.trans_lt hl)
    have hHp:(0:ℝ)<H:=by positivity
    have hh:(M:ℝ)<(p:ℝ)*(H:ℝ):=by
      have hmul:=mul_le_mul_of_nonneg_right hheight hMpos.le
      have hh':(M:ℝ)/(H:ℝ)<p:=by simpa [div_eq_mul_inv,mul_comm] using hmul.trans_lt hl
      exact (div_lt_iff₀ hHp).mp hh'
    have hnat:M<p*H:=by exact_mod_cast hh
    have hpM:M/p≤H:=by
      have hh: M/p<H:=(Nat.div_lt_iff_lt_mul hpr.pos).mpr (by simpa [Nat.mul_comm] using hnat)
      exact hh.le
    have hlogp:7*(H:ℝ)<Real.log (p:ℝ):=(hL M hMl).trans (Real.log_lt_log (mul_pos ha₀ hMpos) hl)
    exact ⟨hpr,hK p hpr hY,hpM,hH,hlogp,hband p hpr hl hu⟩
  have hm:=xing_monotone_cofactor_band A T (Finset.Icc a M) P Q M K j H hj hA hT hd hpool hP
    (fun n hn=>⟨ha.trans_le (Finset.mem_Icc.mp hn).1,(Finset.mem_Icc.mp hn).2⟩) hcond hg
  have hmr:((∑ n∈T,(1:ℚ)/n):ℝ)+(Q.card:ℝ)/M≤((∑ n∈P,(1:ℚ)/n):ℝ):=by
    have hh:=(Rat.cast_le (K:=ℝ)).mpr hm
    push_cast at hh ⊢
    exact hh
  have hpen:(b₀-a₀)/(2*Real.log M)≤(Q.card:ℝ)/M:=by
    apply (div_le_div_iff₀ (by positivity : (0:ℝ)<2*Real.log M) hMpos).mpr
    nlinarith
  linarith
#print axioms xing_monotone_fixed_cofactor_density
end
end Erdos287
