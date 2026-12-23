module
public import BetterPairMajorant
public import Mathlib.Analysis.Complex.Trigonometric
@[expose] public section
namespace Erdos287

theorem better_trig_majorant (x : ℝ) :
    |(1-(47/2000:ℝ))*Real.cos (2*x)*Real.cos (3*x)+(47/2000:ℝ)*Real.cos x| ≤
    (2+Real.cos (4*x)+Real.cos (6*x))/4 +
      (47/2000:ℝ)*((Real.cos (4*x)-1)/4+Real.cos (4*x)-Real.cos (6*x)) := by
  have h4 : Real.cos (4*x)=8*(Real.cos x)^4-8*(Real.cos x)^2+1 := by
    rw [show 4*x=2*(2*x) by ring,Real.cos_two_mul,Real.cos_two_mul]
    ring
  have h6 : Real.cos (6*x)=32*(Real.cos x)^6-48*(Real.cos x)^4+18*(Real.cos x)^2-1 := by
    rw [show 6*x=2*(3*x) by ring,Real.cos_two_mul,Real.cos_three_mul]
    ring
  rw [Real.cos_two_mul,Real.cos_three_mul,h4,h6]
  have h := better_pair_majorant (Real.cos x) (Real.neg_one_le_cos x) (Real.cos_le_one x)
  unfold pairF pairG at h
  convert h using 1 <;> ring
#print axioms better_trig_majorant
end Erdos287
