import CompactPengSmallProfileMellin
import CompactPengWeightedTensor
import Mathlib.Tactic
open MeasureTheory Set
open scoped FourierTransform
namespace Erdos287.CompactPole
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem compact_small_mellin_continuous (u:ℝ→ℝ) (a:ℝ)
    (ha:0<a) (ha':a≤1/2) (hu:Continuous u) (hEnd:∀ x≥1,u x=0) :
    Continuous (compactSmallMellin u a) := by
  let f:ℝ→ℂ:=fun t=>((Real.exp t*compactSmallProfile u a t:ℝ):ℂ)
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
  unfold compactSmallMellin
  change Continuous (fun s=>((2*Real.pi:ℝ):ℂ)⁻¹ * (𝓕 f) (-s/(2*Real.pi)))
  exact continuous_const.mul (hF.comp (by fun_prop))

/-- The actual auxiliary density pays the required weighted integral
with no extra numerical factor beyond the original 2^(k³) budget. -/
theorem compact_small_mellin_weighted (k r:ℕ) (hk:2000≤k) (a:ℝ)
    (ha:0<a) (ha':a≤1/2) (haLow:1/a≤(k:ℝ)^3) (hr:r+2≤60*k+60) :
    ∃ u:ℝ→ℝ, ContDiff ℝ (60*k+60:ℕ) u ∧
      (∀ t≤0,u t=1) ∧ (∀ t≥1,u t=0) ∧
      (∀ s:ℝ, 4*((1+|s|)^(60*k+60)*‖compactSmallMellin u a s‖)≤(2:ℝ)^(k^3)) ∧
      Integrable (fun s=>‖compactSmallMellin u a s‖*(1+|s|)^r) ∧
      (∫ s,‖compactSmallMellin u a s‖*(1+|s|)^r)≤(2:ℝ)^(k^3) := by
  obtain ⟨u,hu,h0,h1,hB⟩:=compact_small_mellin_budget k hk a ha ha' haLow
  refine ⟨u,hu,h0,h1,hB,?_⟩
  have hc:=compact_small_mellin_continuous u a ha ha' hu.continuous h1
  have hbound:∀ s,(1+|s|)^(60*k+60)*‖compactSmallMellin u a s‖≤(2:ℝ)^(k^3)/4:=by
    intro s; linarith [hB s]
  have h:=compact_weighted_integral (compactSmallMellin u a) r (60*k+60) ((2:ℝ)^(k^3)/4) hc (by positivity) hr hbound
  refine ⟨h.1,h.2.trans (by ring_nf; rfl)⟩

#print axioms compact_small_mellin_continuous
#print axioms compact_small_mellin_weighted
end Erdos287.CompactPole
