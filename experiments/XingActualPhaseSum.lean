import XingSignedPhaseNorm
import XingWeightedCombinedSum
open Filter
open scoped Topology BigOperators
namespace Erdos287

/-- The phase norm bound holds for the actual reciprocal phases,
not just unsigned distance proxies. -/
theorem xing_actual_phase_sum (k:ℕ) (hk:64≤k) :
    ∀ᶠ h:ℕ in atTop,∃ y≤h/16,∀ B:Finset ℕ,∀ F:Finset ℤ,∀ u:ℕ→ℝ,
      B.card≤2^(5*h/2) → F.card≤xingOddLCM (2^y) →
      (∀ n:ℕ,1/4≤u n ∧ u n≤3/4) →
      (∀ f∈F,(2:ℤ)^(7*h/4)≤f ∧ 2*f≤(xingOddLCM (2^y):ℤ)) →
      (∑ f∈F,‖∏ n∈((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter
          fun n=>0<n∧n∣xingOddLCM (2^y))\B,
        ((1-(u n:ℂ))+(u n:ℂ)*Complex.exp
          (2*(Real.pi:ℂ)*(((f:ℝ)/n:ℝ):ℂ)*Complex.I))‖)≤
        Real.exp (-((2:ℝ)^(h/3))/16) := by
  filter_upwards [xing_weighted_combined_sum k hk] with h hh
  obtain ⟨y,hy,hs⟩:=hh
  refine ⟨y,hy,?_⟩
  intro B F u hB hF hu hf
  have H:=hs B F u hB hF hu hf
  apply le_trans _ H
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro f hm
  rw [norm_prod,norm_prod]
  apply Finset.prod_congr rfl
  intro n hn
  have hn0:0<n:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1).2.1
  have hnI:(0:ℤ)<n:=by exact_mod_cast hn0
  simpa only [Int.cast_natCast] using xing_weighted_phase_distance (u n) f (n:ℤ) hnI

#print axioms xing_actual_phase_sum
end Erdos287
