import XingCyclicSumTransfer
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000

/-- The positive half of the minor arcs in the actual cyclic inversion. -/
theorem xing_cyclic_positive_tail (k:ℕ) (hk:64≤k) :
    ∀ᶠ h:ℕ in atTop,∃ y≤h/16,∀ B:Finset ℕ,∀ u:ℕ→ℝ,
      B.card≤2^(5*h/2) → (∀ n:ℕ,1/4≤u n ∧ u n≤3/4) →
      let Q:=xingOddLCM (2^y)
      letI : NeZero Q := ⟨(xing_odd_lcm_pos _).ne'⟩
      let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter
          fun n=>0<n∧n∣Q)\B
      let F:Finset (ZMod Q):=Finset.univ.filter fun t=>(2:ℤ)^(7*h/4)≤t.valMinAbs
      (∑ t∈F,‖∏ n∈S,(((1-(u n:ℂ))+(u n:ℂ)*ZMod.stdAddChar (t*((Q/n:ℕ):ZMod Q))))‖)≤
        Real.exp (-((2:ℝ)^(h/3))/16) := by
  classical
  filter_upwards [xing_actual_phase_sum k hk] with h hh
  obtain ⟨y,hy,hs⟩:=hh
  refine ⟨y,hy,?_⟩
  intro B u hb hu
  dsimp
  let Q:=xingOddLCM (2^y)
  letI : NeZero Q := ⟨(xing_odd_lcm_pos _).ne'⟩
  let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter fun n=>0<n∧n∣Q)\B
  let F:Finset (ZMod Q):=Finset.univ.filter fun t=>(2:ℤ)^(7*h/4)≤t.valMinAbs
  let G:=F.image ZMod.valMinAbs
  have hG:G.card≤Q:= (Finset.card_image_le).trans (by
    have h:=Finset.card_filter_le (s:=(Finset.univ:Finset (ZMod Q))) (p:=fun t=>(2:ℤ)^(7*h/4)≤t.valMinAbs)
    simpa [F,ZMod.card] using h)
  have hf:∀ f∈G,(2:ℤ)^(7*h/4)≤f ∧ 2*f≤(Q:ℤ):=by
    intro f hf
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hf
    have h:=t.valMinAbs_mem_Ioc
    exact ⟨(Finset.mem_filter.mp ht).2,by have hu:=h.2;change t.valMinAbs*2≤(Q:ℤ) at hu;omega⟩
  have H:=hs B G u hb hG hu hf
  change (∑ t∈F,‖∏ n∈S,((1-(u n:ℂ))+(u n:ℂ)*ZMod.stdAddChar (t*((Q/n:ℕ):ZMod Q)))‖)≤_
  have hS:∀ n∈S,0<n∧n∣Q:=fun n hn=>(Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1).2
  rw [xing_cyclic_sum_transfer Q S F u hS]
  exact H

#print axioms xing_cyclic_positive_tail
end Erdos287
