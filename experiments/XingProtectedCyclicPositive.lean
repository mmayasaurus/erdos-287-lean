import XingCyclicSumTransfer
import XingProtectedActualPhaseSum
open Filter
open scoped Topology BigOperators
namespace Erdos287
open Classical
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 1000000

/-- The positive half of the minor arcs in the actual cyclic inversion. -/
theorem xing_protected_cyclic_positive (k d:ℕ) (hk:64≤k) :
    ∀ᶠ h:ℕ in atTop,∃ y≤h/16,∀ J:ℕ,0<J→J≤2^(d*(Nat.log 2 (h-y)+1))→17*J+1<2^(3*h-1)→∀ B:Finset ℕ,∀ u:ℕ→ℝ,
      B.card≤2^(5*h/2) → (∀ n:ℕ,1/4≤u n ∧ u n≤3/4) →
      let Q:=xingOddLCM (2^y)
      letI : NeZero Q := ⟨(xing_odd_lcm_pos _).ne'⟩
      let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter
          fun n=>0<n∧n∣Q∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q)\B
      let F:Finset (ZMod Q):=Finset.univ.filter fun t=>(2:ℤ)^(7*h/4)≤t.valMinAbs
      (∑ t∈F,‖∏ n∈S,(((1-(u n:ℂ))+(u n:ℂ)*ZMod.stdAddChar (t*((Q/n:ℕ):ZMod Q))))‖)≤
        Real.exp (-((2:ℝ)^(h/3))/16) := by
  classical
  filter_upwards [xing_protected_actual_phase_sum k d hk] with h hh
  obtain ⟨y,hy,hs⟩:=hh
  refine ⟨y,hy,?_⟩
  intro J hJ hJb hJL B u hb hu
  dsimp
  let Q:=xingOddLCM (2^y)
  letI : NeZero Q := ⟨(xing_odd_lcm_pos _).ne'⟩
  let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter fun n=>0<n∧n∣Q∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q)\B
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
  have H:=hs J hJ hJb hJL B G u hb hG hu hf
  change (∑ t∈F,‖∏ n∈S,((1-(u n:ℂ))+(u n:ℂ)*ZMod.stdAddChar (t*((Q/n:ℕ):ZMod Q)))‖)≤_
  have hS:∀ n∈S,0<n∧n∣Q:=fun n hn=>⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1).2.1,(Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1).2.2.1⟩
  rw [xing_cyclic_sum_transfer Q S F u hS]
  exact H

#print axioms xing_protected_cyclic_positive
end Erdos287
