module
public import GeneralPairMajorant
public import Mathlib.Analysis.Complex.Trigonometric
@[expose] public section
namespace Erdos287

theorem general_trig_majorant (x : ℝ) :
    |(1-(49/1000:ℝ))*Real.cos (2*x)*Real.cos (3*x)+(49/1000:ℝ)*Real.cos x| ≤
    (491/1000:ℝ)+(2957/10000:ℝ)*Real.cos (4*x)+(2133/10000:ℝ)*Real.cos (6*x) := by
  have h4 : Real.cos (4*x)=8*(Real.cos x)^4-8*(Real.cos x)^2+1 := by
    rw [show 4*x=2*(2*x) by ring,Real.cos_two_mul,Real.cos_two_mul]
    ring
  have h6 : Real.cos (6*x)=32*(Real.cos x)^6-48*(Real.cos x)^4+18*(Real.cos x)^2-1 := by
    rw [show 6*x=2*(3*x) by ring,Real.cos_two_mul,Real.cos_three_mul]
    ring
  rw [Real.cos_two_mul,Real.cos_three_mul,h4,h6]
  have h := general_pair_majorant (Real.cos x) (Real.neg_one_le_cos x) (Real.cos_le_one x)
  unfold generalF generalG at h
  convert h using 1 <;> ring
#print axioms general_trig_majorant
end Erdos287
