import XingCentralPhasePositive
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 400000

/-- For a grid target equal to the mean, the central phase is exactly
the target character used in finite Fourier inversion. -/
theorem xing_central_cyclic_positive (Q h:ℕ) [NeZero Q] (hh:64≤h)
    (S:Finset ℕ) (u:ℕ→ℝ) (r:ℤ) (t:ZMod Q)
    (hS:∀ n∈S,0<n∧n∣Q∧2^(3*h-1)≤n∧n≤2^(3*h))
    (hu:∀ n∈S,0≤u n∧u n≤1)
    (hr:∑ n∈S,u n/n=(r:ℝ)/Q)
    (ht:t.valMinAbs.natAbs≤2^(7*h/4)):
    0≤(ZMod.stdAddChar (-(t*(r:ZMod Q)))*
       ∏ n∈S,((1-(u n:ℂ))+(u n:ℂ)*ZMod.stdAddChar (t*((Q/n:ℕ):ZMod Q)))).re := by
  let f:=t.valMinAbs
  have H:=xing_central_phase_positive h hh S (fun n hn=>(hS n hn).2.2) u hu f ht
  have hmean:∑ n∈S,u n*(2*Real.pi*(f:ℝ)/n)=2*Real.pi*(f:ℝ)*((r:ℝ)/Q):=by
    rw [←hr,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    ring
  rw [hmean] at H
  have htarget:ZMod.stdAddChar (-(t*(r:ZMod Q)))=
      Complex.exp (-((2*Real.pi*(f:ℝ)*((r:ℝ)/Q):ℝ):ℂ)*Complex.I):=by
    have he:-(t*(r:ZMod Q))=((-f*r:ℤ):ZMod Q):=by simp [f,ZMod.coe_valMinAbs]
    rw [he,ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  rw [htarget]
  have hprod:(∏ n∈S,((1-(u n:ℂ))+(u n:ℂ)*ZMod.stdAddChar (t*((Q/n:ℕ):ZMod Q))))=
      ∏ n∈S,((1-(u n:ℂ))+(u n:ℂ)*Complex.exp (((2*Real.pi*(f:ℝ)/n:ℝ):ℂ)*Complex.I)):=by
    apply Finset.prod_congr rfl
    intro n hn
    have hc:=xing_cyclic_reciprocal_phase Q n f (hS n hn).1 (hS n hn).2.1
    rw [show (f:ZMod Q)=t by exact ZMod.coe_valMinAbs t] at hc
    rw [hc]
    congr 2
    push_cast
    ring
  rw [hprod]
  exact H

#print axioms xing_central_cyclic_positive
end Erdos287
