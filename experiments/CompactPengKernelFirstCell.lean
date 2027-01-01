import CompactPengKernelConcreteBudget
import CompactPengKernelTensorPartition
import Mathlib.Tactic
open scoped FourierTransform Nat
namespace Erdos287.CompactPole

/-- The j=0 case is represented by a difference cell on the entire
regularized domain: u(t/h+1) generally does not vanish just to the
left of zero. Instead use a shift by 2, which is already zero there.
The difference is identically zero to the left of the pole. -/
noncomputable def kernelFirstSafeCell (u:ℝ→ℝ) (h:ℝ) (t:ℝ) : ℝ :=
    kernelSafeCell u h 0 2 t

theorem kernel_first_safe_agrees (u:ℝ→ℝ) (h t:ℝ) (hh:0<h)
    (hL:∀ t≤0,u t=1) (hU:∀ t≥1,u t=0) (ht:0≤t) :
    kernelFirstSafeCell u h t=cutoffCell u 0 (t/h)*(1/(1+t/h)) := by
  unfold kernelFirstSafeCell
  rw [kernel_safe_cell_agrees u h 0 2 t hh hL ht]
  have he:1≤t/h+2:=by linarith [div_nonneg ht hh.le]
  rw [hU _ he]
  simp [cutoffCell]

/-- Derivative and Fourier arguments are unchanged for two arbitrary
shifts, so the first cell is covered without a separate analytic
estimate. -/
theorem kernel_two_shift_fourier (u:ℝ→ℝ) (h a c b R:ℝ) (n:ℕ) (w:ℝ)
    (hh:0<h) (hh1:h≤2) (hb:b≤1) (hR:0≤R) (hscale:1≤(5*R+2)/h)
    (hA:1≤b/h+a) (hB:1≤b/h+c)
    (hu:ContDiff ℝ n u)
    (hU:∀ t≥1,u t=0)
    (hD:∀ j≤n,∀ x:ℝ,|iteratedDeriv j u x|≤R^j) :
    let f:=kernelSafeCell u h a c
    let F:ℝ→ℝ:=fun t=>Real.exp t*kernelExtPrimitive f u h b t
    (1+|w|)^n*‖𝓕 (fun t=>((F t:ℝ):ℂ)) w‖≤
      96*2^n*(n !:ℕ)*(1+(9*R+2)/h)^n := by
  let f:=kernelSafeCell u h a c
  have hf:ContDiff ℝ n f:=kernel_safe_cell_smooth u h a c n hh hu hU
  have hF:∀ j≤n,∀ x:ℝ,|iteratedDeriv j f x|≤(4*(n !:ℕ))*((5*R+2)/h)^j:=by
    intro j hj x
    have hu':ContDiff ℝ j u:=hu.of_le (by exact_mod_cast hj)
    refine (kernel_safe_derivative u h a c x R j hh hR hu' hU (fun i hi=>hD i (hi.trans hj))).trans ?_
    have hfac:(j !:ℝ)≤(n !:ℝ):=by exact_mod_cast Nat.factorial_le hj
    gcongr
  have hEnd:∀ x≥b,f x=0:=by
    intro x hx
    have he:b/h≤x/h:=div_le_div_of_nonneg_right hx hh.le
    have h1:1≤x/h+a:=by linarith
    have h2:1≤x/h+c:=by linarith
    unfold f kernelSafeCell
    rw [hU _ h1,hU _ h2,sub_self,mul_zero,zero_mul]
  have he:=kernel_actual_fourier_transfer f u h b (4*(n !:ℕ)) ((5*R+2)/h) R n w hh hh1 hb (by positivity) hscale hR hf hu hF hEnd hD hU
  change _≤_
  convert he using 1 <;> rw [show 1+(9*R+2)/h=1+4*R/h+(5*R+2)/h by ring] <;> ring

#print axioms kernel_first_safe_agrees
#print axioms kernel_two_shift_fourier
end Erdos287.CompactPole
