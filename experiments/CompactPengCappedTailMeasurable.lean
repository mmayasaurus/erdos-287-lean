import CompactPengCappedContinuity
open MeasureTheory Set Filter
namespace Erdos287.CompactPole
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
theorem compact_actual_capped_tail_continuous_map {k n W:ℕ} (m:ℕ) (hn:n≤k) (hk:26≤k) (hm:60*k+60≤m)
    (f:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k)) (g:ℝ→ℂ)
    (hf:∀ i j,Continuous (f i j))
    (h:∀ i j s,(1+|s|)^m*‖f i j s‖≤(2:ℝ)^(k^3))
    (hg:Continuous g) (hb:∀ s,4*((1+|s|)^m*‖g s‖)≤(2:ℝ)^(k^3))
    (N P:ℝ) (hN:1<N) (hv:2≤Real.log N) (hP:0<P)
    (hPinv:P⁻¹≤(2+Real.log N)^4) (F:ℂ) (hF:‖F‖≤1)
    (y:ℕ) (i j:Fin k) (s t:CompactAugCoord k→Fin k→ℝ)
    (hs:Continuous s) (ht:Continuous t) :
    let E:=fun z=>((P:ℂ)⁻¹*F^n*(((Real.log N):ℂ)^n))*compactAugPairDensity k f A g z*
      (∏' p:OutsidePrime W,∑ a:PrimeState k,markedCappedStateWeight N y i j p a (s z) (t z))
    (∫ z in compactAugHighFrequency k ((Real.log N)^(1/3:ℝ)), ‖E z‖)≤
      (2:ℝ)^(k^5+2*k^3+12*k+4)*(Real.log N)⁻¹ := by
  have hMeas:= (compact_capped_euler_measurable (W:=W) hN y i j).comp (hs.prodMk ht).measurable
  exact compact_actual_capped_tail m hn hk hm f A g hf h hg hb N P hN hv hP hPinv F hF y i j s t hMeas.aestronglyMeasurable

#print axioms compact_actual_capped_tail_continuous_map
end
end Erdos287.CompactPole
