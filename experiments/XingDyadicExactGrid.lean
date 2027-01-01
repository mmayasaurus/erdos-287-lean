import XingDyadicExactResidue
import XingExactRealGrid
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- Exact (not merely approximate) rational targets on the smooth grid,
provided they are attainable means of bounded probabilities and the
pool's total reciprocal mass is below one. This does not impose the
original gap condition on T by itself. -/
theorem xing_dyadic_exact_grid (k:ℕ) (hk:64≤k):
    ∀ᶠ h:ℕ in atTop,∃ y≤h/16,∀ B:Finset ℕ,∀ u:ℕ→ℝ,∀ r:ℕ,
      B.card≤2^(5*h/2) → (∀ n:ℕ,1/4≤u n∧u n≤3/4) →
      let Q:=xingOddLCM (2^y)
      let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter fun n=>0<n∧n∣Q)\B
      r<Q → (∑ n∈S,(1:ℚ)/n<1) →
      (∑ n∈S,u n/n=(r:ℝ)/Q) →
      ∃ T⊆S,∑ n∈T,(1:ℚ)/n=(r:ℚ)/Q := by
  filter_upwards [xing_dyadic_exact_residue k hk] with h hh
  obtain ⟨y,hy,hs⟩:=hh
  refine ⟨y,hy,?_⟩
  intro B u r hB hu
  dsimp
  let Q:=xingOddLCM (2^y)
  letI : NeZero Q:=⟨(xing_odd_lcm_pos _).ne'⟩
  let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter fun n=>0<n∧n∣Q)\B
  intro hr hmass hmean
  obtain ⟨T,hT,hres⟩:=hs B u (r:ℤ) hB hu (by simpa only [Int.cast_natCast] using hmean)
  refine ⟨T,hT,?_⟩
  exact xing_exact_real_grid Q S T r hT
    (fun n hn=>(Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1).2) hmass hr
    (by simpa only [Int.cast_natCast] using hres)

#print axioms xing_dyadic_exact_grid
end Erdos287
