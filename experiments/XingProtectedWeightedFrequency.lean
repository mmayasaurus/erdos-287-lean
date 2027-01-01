import XingWeightedEnergyBound
import XingProtectedCombinedEnergy
open Filter
open scoped Topology BigOperators
namespace Erdos287
open Classical
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 1000000

/-- The identical pool, with deletion M^(5/6), works for arbitrary
nonuniform probabilities bounded between 1/4 and 3/4. -/
theorem xing_protected_weighted_frequency (k d:ℕ) (hk:64≤k) :
    ∀ᶠ h:ℕ in atTop,∃ y≤h/16,∀ J:ℕ,0<J→J≤2^(d*(Nat.log 2 (h-y)+1))→17*J+1<2^(3*h-1)→∀ B:Finset ℕ,∀ f:ℤ,∀ u:ℕ→ℝ,
      B.card≤2^(5*h/2) →
      (2:ℤ)^(7*h/4)≤f → 2*f≤(xingOddLCM (2^y):ℤ) →
      (∀ n:ℕ,1/4≤u n ∧ u n≤3/4) →
      ‖∏ n∈((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter
          fun n=>0<n∧n∣xingOddLCM (2^y)∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q)\B,
        ((1-(u n:ℂ))+(u n:ℂ)*Complex.exp
          (2*(Real.pi:ℂ)*((((xingDist f n).toNat:ℝ)/n:ℝ):ℂ)*Complex.I))‖≤
        Real.exp (-((2:ℝ)^(h/3))/8) := by
  filter_upwards [xing_protected_combined_energy k d hk] with h hh
  obtain ⟨y,hy,he⟩:=hh
  refine ⟨y,hy,?_⟩
  intro J hJ hJb hJL B f u hb hf hq hu
  let S:Finset ℕ:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter fun n=>0<n∧n∣xingOddLCM (2^y)∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q) \ B
  have hs:∀ n∈S,0<n:=fun n hn=>(Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1).2.1
  have hu':∀ n∈S,(1/4:ℝ)≤u n ∧ u n≤1-1/4:=fun n _=>⟨(hu n).1,by have :=(hu n).2;linarith⟩
  have hbnd:=xing_weighted_energy_bound S f ((2:ℚ)^(h/3)) u (1/4)
    (by norm_num) (by norm_num) hu' hs
    ((he J hJ hJb hJL).2 B f hb hf hq)
  have hcast:(((2:ℚ)^(h/3):ℚ):ℝ)=(2:ℝ)^(h/3):=by push_cast;rfl
  rw [hcast] at hbnd
  have harg: -2*(1/4:ℝ)^2*(2:ℝ)^(h/3) = -((2:ℝ)^(h/3))/8:=by ring
  rw [harg] at hbnd
  exact hbnd

#print axioms xing_protected_weighted_frequency
end Erdos287
