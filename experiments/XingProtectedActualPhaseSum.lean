import XingSignedPhaseNorm
import XingProtectedWeightedSum
open Filter
open scoped Topology BigOperators
namespace Erdos287
open Classical
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- The phase norm bound holds for the actual reciprocal phases,
not just unsigned distance proxies. -/
theorem xing_protected_actual_phase_sum (k d:ℕ) (hk:64≤k) :
    ∀ᶠ h:ℕ in atTop,∃ y≤h/16,∀ J:ℕ,0<J→J≤2^(d*(Nat.log 2 (h-y)+1))→17*J+1<2^(3*h-1)→∀ B:Finset ℕ,∀ F:Finset ℤ,∀ u:ℕ→ℝ,
      B.card≤2^(5*h/2) → F.card≤xingOddLCM (2^y) →
      (∀ n:ℕ,1/4≤u n ∧ u n≤3/4) →
      (∀ f∈F,(2:ℤ)^(7*h/4)≤f ∧ 2*f≤(xingOddLCM (2^y):ℤ)) →
      (∑ f∈F,‖∏ n∈((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter
          fun n=>0<n∧n∣xingOddLCM (2^y)∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q)\B,
        ((1-(u n:ℂ))+(u n:ℂ)*Complex.exp
          (2*(Real.pi:ℂ)*(((f:ℝ)/n:ℝ):ℂ)*Complex.I))‖)≤
        Real.exp (-((2:ℝ)^(h/3))/16) := by
  filter_upwards [xing_protected_weighted_sum k d hk] with h hh
  obtain ⟨y,hy,hs⟩:=hh
  refine ⟨y,hy,?_⟩
  intro J hJ hJb hJL B F u hB hF hu hf
  have H:=hs J hJ hJb hJL B F u hB hF hu hf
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

#print axioms xing_protected_actual_phase_sum
end Erdos287
