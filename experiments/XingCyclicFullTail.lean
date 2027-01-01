import XingCyclicSymmetricTail
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000

/-- The positive half of the minor arcs in the actual cyclic inversion. -/
theorem xing_cyclic_full_tail (k:ℕ) (hk:64≤k) :
    ∀ᶠ h:ℕ in atTop,∃ y≤h/16,∀ B:Finset ℕ,∀ u:ℕ→ℝ,
      B.card≤2^(5*h/2) → (∀ n:ℕ,1/4≤u n ∧ u n≤3/4) →
      let Q:=xingOddLCM (2^y)
      letI : NeZero Q := ⟨(xing_odd_lcm_pos _).ne'⟩
      let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter
          fun n=>0<n∧n∣Q)\B
      let F:Finset (ZMod Q):=Finset.univ.filter fun t=>(2:ℕ)^(7*h/4)≤t.valMinAbs.natAbs
      (∑ t∈F,‖∏ n∈S,(((1-(u n:ℂ))+(u n:ℂ)*ZMod.stdAddChar (t*((Q/n:ℕ):ZMod Q))))‖)≤
        2*Real.exp (-((2:ℝ)^(h/3))/16) := by
  classical
  filter_upwards [xing_cyclic_positive_tail k hk] with h hh
  obtain ⟨y,hy,hs⟩:=hh
  refine ⟨y,hy,?_⟩
  intro B u hb hu
  dsimp
  let Q:=xingOddLCM (2^y)
  letI : NeZero Q := ⟨(xing_odd_lcm_pos _).ne'⟩
  let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter fun n=>0<n∧n∣Q)\B
  apply xing_cyclic_symmetric_tail Q (2^(7*h/4)) S u (by positivity)
  have H:=hs B u hb hu
  push_cast
  exact H

#print axioms xing_cyclic_full_tail
end Erdos287
