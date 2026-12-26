import JointSortedLayerCount
import JointActualDigitStep
open scoped BigOperators
namespace Erdos287

/-- A simple explicit size inequality. With x=M/d and a
fixed watched-prime product C, the square-root growth of the
previous-layer count beats the available interior reserve. -/
theorem joint_real_budget (x r C K M:ℝ) (hx:0<x) (hr:1≤r) (hC:1≤C)
    (hK:K=(64*C*r)^2) (hMK:16*r*K*C≤M)
    (hxK:K<x) (hlog:0≤Real.logb 2 x) (hlogb:Real.logb 2 x≤Real.sqrt x) :
    4*r+2*r*Real.logb 2 x+2*r*K*x/M+1 < x/(2*C) - 1 := by
  have hK0:0<K:=by rw [hK];positivity
  have hM0:0<M:=by nlinarith [mul_pos (show 0<r by linarith) (mul_pos hK0 (show 0<C by linarith))]
  have hS:Real.sqrt x>64*C*r:=by
    apply (Real.lt_sqrt (by positivity)).2
    rwa [←hK]
  have hs0:0<Real.sqrt x:=Real.sqrt_pos.2 hx
  have hs:Real.sqrt x^2=x:=Real.sq_sqrt hx.le
  have h1:2*r*K*x/M≤x/(8*C):=by
    apply (div_le_div_iff₀ hM0 (by positivity : 0<8*C)).2
    have hh:=mul_le_mul_of_nonneg_right hMK hx.le
    nlinarith
  have h2:2*r*Real.logb 2 x≤x/(32*C):=by
    apply (le_div_iff₀ (by positivity : 0<32*C)).2
    have hh:=mul_le_mul_of_nonneg_left hlogb (show 0≤2*r by positivity)
    have hm:=mul_lt_mul_of_pos_right hS hs0
    nlinarith [mul_le_mul_of_nonneg_right hh (show 0≤32*C by positivity)]
  have h3:4*r+2<x/(8*C):=by
    apply (lt_div_iff₀ (by positivity : 0<8*C)).2
    have hcr:1≤C*r:=by nlinarith
    have hk:K≥4096*C*r:=by rw [hK];nlinarith [mul_le_mul_of_nonneg_left hcr (show 0≤C*r by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hr (show 0≤C by linarith)]
  have h4:0<x/(32*C):=by positivity
  have h5:0<x/(8*C):=by positivity
  have heq:x/(2*C)=16*(x/(32*C)):=by ring
  have heq2:x/(8*C)=4*(x/(32*C)):=by ring
  linarith
#print axioms joint_real_budget
end Erdos287
