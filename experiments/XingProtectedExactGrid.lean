import XingProtectedExactResidue
import XingExactRealGrid
open Filter
open scoped Topology BigOperators
namespace Erdos287
open Classical
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 500000

/-- Exact (not merely approximate) rational targets on the smooth grid,
provided they are attainable means of bounded probabilities and the
pool's total reciprocal mass is below one. This does not impose the
original gap condition on T by itself. -/
theorem xing_protected_exact_grid (k d:ℕ) (hk:64≤k):
    ∀ᶠ h:ℕ in atTop,∃ y≤h/16,∀ J:ℕ,0<J→J≤2^(d*(Nat.log 2 (h-y)+1))→17*J+1<2^(3*h-1)→∀ B:Finset ℕ,∀ u:ℕ→ℝ,∀ r:ℕ,
      B.card≤2^(5*h/2) → (∀ n:ℕ,1/4≤u n∧u n≤3/4) →
      let Q:=xingOddLCM (2^y)
      let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter fun n=>0<n∧n∣Q∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q)\B
      r<Q → (∑ n∈S,(1:ℚ)/n<1) →
      (∑ n∈S,u n/n=(r:ℝ)/Q) →
      ∃ T⊆S,∑ n∈T,(1:ℚ)/n=(r:ℚ)/Q := by
  filter_upwards [xing_protected_exact_residue k d hk] with h hh
  obtain ⟨y,hy,hs⟩:=hh
  refine ⟨y,hy,?_⟩
  intro J hJ hJb hJL B u r hB hu
  dsimp
  let Q:=xingOddLCM (2^y)
  letI : NeZero Q:=⟨(xing_odd_lcm_pos _).ne'⟩
  let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter fun n=>0<n∧n∣Q∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q)\B
  intro hr hmass hmean
  obtain ⟨T,hT,hres⟩:=hs J hJ hJb hJL B u (r:ℤ) hB hu (by simpa only [Int.cast_natCast] using hmean)
  refine ⟨T,hT,?_⟩
  exact xing_exact_real_grid Q S T r hT
    (fun n hn=>⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1).2.1,(Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1).2.2.1⟩) hmass hr
    (by simpa only [Int.cast_natCast] using hres)

#print axioms xing_protected_exact_grid
end Erdos287
