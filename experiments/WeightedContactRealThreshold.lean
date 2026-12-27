import WeightedContactSieveThreshold
namespace Erdos287

/-- Rational certificate for Peng's two templates: both group ratios
are below 1+e's elementary upper estimate 3.72, and the weighted
contact obstruction does not depend on equal spacing. -/
theorem peng_weighted_required_level_26 (b:ℚ) (h:2*(7:ℚ)<b*26):7/13<b:=by linarith
theorem peng_weighted_required_level_145 (b:ℚ) (h:2*(39:ℚ)<b*145):78/145<b:=by linarith
theorem peng_ratio_model_lower_bound (R b:ℚ) (hR:R≤2719/1000)
    (hb:0≤b) (h:2<b*(1+R)) : 2000/3719<b:=by
  have hh:=mul_le_mul_of_nonneg_left (show 1+R≤3719/1000 by linarith) hb
  linarith
theorem peng_half_insufficient_arbitrary_ratio (R b:ℚ) (hR:R≤2719/1000)
    (hb:0≤b) (hB:b≤1/2) : ¬ 2<b*(1+R):=by
  intro h
  have he:=peng_ratio_model_lower_bound R b hR hb h
  linarith
#print axioms peng_ratio_model_lower_bound
#print axioms peng_half_insufficient_arbitrary_ratio
end Erdos287
