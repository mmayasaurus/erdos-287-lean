import CompactPengSmallMellinMass
import CompactPengSmallProfileWeighted
open MeasureTheory Set
open scoped FourierTransform
namespace Erdos287.CompactPole
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 100000
theorem compact_small_mellin_mass_of_cutoff (u:ℝ→ℝ) (a R:ℝ)
    (ha:0<a) (ha':a≤1/2) (hR:0≤R)
    (hu:ContDiff ℝ 2 u)
    (hU:∀ j≤(2:ℕ),∀ x:ℝ,|iteratedDeriv j u x|≤R^j)
    (hStart:∀ t≤0,u t=1) (hEnd:∀ t≥1,u t=0) :
    (∫ s,compactSmallMellin u a s)=1 := by
  let f:ℝ→ℂ:=fun t=>((Real.exp t*compactSmallProfile u a t:ℝ):ℂ)
  have hcu : Continuous u := hu.continuous
  have hf:Continuous f:=by unfold f compactSmallProfile; fun_prop
  have hs:tsupport f⊆Icc (-1:ℝ) 1:=by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    by_contra hnot
    have hZ:f t=0:=by
      by_cases h:t < -1
      · have harg:1≤-4*t/a-1:=by
          have hh:2≤-4*t/a := (le_div_iff₀ ha).2 (by linarith)
          linarith
        change ((Real.exp t*(u (-4*t/a-1)*u (t/a-1)):ℝ):ℂ)=0
        rw [hEnd _ harg]; push_cast; ring
      · have h':1<t:=by
          exact lt_of_not_ge (fun hh=>hnot ⟨le_of_not_gt h,hh⟩)
        have harg:1≤t/a-1:=by
          have hh:2≤t/a := (le_div_iff₀ ha).2 (by linarith)
          linarith
        change ((Real.exp t*(u (-4*t/a-1)*u (t/a-1)):ℝ):ℂ)=0
        rw [hEnd _ harg]; push_cast; ring
    exact ht hZ
  have hcompact:HasCompactSupport f:=isCompact_Icc.of_isClosed_subset isClosed_closure hs
  have hi:Integrable f:=hf.integrable_of_hasCompactSupport hcompact

  have hF:Continuous (𝓕 f):=VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hi
  have hbound : ∀ w : ℝ, (1+|w|)^2*‖𝓕 f w‖ ≤ 4*2^2*(3*(1+5*R/a)^2) := by
    intro w
    exact compact_small_profile_fourier u a R w 2 ha ha' hR hu hU hEnd
  have hFI : Integrable (𝓕 f) := by
    have h := (compact_weighted_integral (𝓕 f) 0 2 (4*2^2*(3*(1+5*R/a)^2)) hF (by positivity) (by omega) hbound).1
    have hb : Integrable (fun s ↦ ‖𝓕 f s‖) := by simpa only [pow_zero,mul_one] using h
    exact (integrable_norm_iff hF.aestronglyMeasurable).mp hb
  exact compact_small_mellin_mass u a ha hStart hf hi hFI
#print axioms compact_small_mellin_mass_of_cutoff
end
end Erdos287.CompactPole
