import XingCyclicSymmetricTail
import XingProtectedCyclicPositive
open Filter
open scoped Topology BigOperators
namespace Erdos287
open Classical
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 1000000

/-- The positive half of the minor arcs in the actual cyclic inversion. -/
theorem xing_protected_cyclic_full (k d:ℕ) (hk:64≤k) :
    ∀ᶠ h:ℕ in atTop,∃ y≤h/16,∀ J:ℕ,0<J→J≤2^(d*(Nat.log 2 (h-y)+1))→17*J+1<2^(3*h-1)→∀ B:Finset ℕ,∀ u:ℕ→ℝ,
      B.card≤2^(5*h/2) → (∀ n:ℕ,1/4≤u n ∧ u n≤3/4) →
      let Q:=xingOddLCM (2^y)
      letI : NeZero Q := ⟨(xing_odd_lcm_pos _).ne'⟩
      let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter
          fun n=>0<n∧n∣Q∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q)\B
      let F:Finset (ZMod Q):=Finset.univ.filter fun t=>(2:ℕ)^(7*h/4)≤t.valMinAbs.natAbs
      (∑ t∈F,‖∏ n∈S,(((1-(u n:ℂ))+(u n:ℂ)*ZMod.stdAddChar (t*((Q/n:ℕ):ZMod Q))))‖)≤
        2*Real.exp (-((2:ℝ)^(h/3))/16) := by
  classical
  filter_upwards [xing_protected_cyclic_positive k d hk] with h hh
  obtain ⟨y,hy,hs⟩:=hh
  refine ⟨y,hy,?_⟩
  intro J hJ hJb hJL B u hb hu
  dsimp
  let Q:=xingOddLCM (2^y)
  letI : NeZero Q := ⟨(xing_odd_lcm_pos _).ne'⟩
  let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter fun n=>0<n∧n∣Q∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q)\B
  apply xing_cyclic_symmetric_tail Q (2^(7*h/4)) S u (by positivity)
  have H:=hs J hJ hJb hJL B u hb hu
  push_cast
  exact H

#print axioms xing_protected_cyclic_full
end Erdos287
