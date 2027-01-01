import CompactPengKernelRegularizedCell
import Mathlib.Tactic
open scoped Nat
namespace Erdos287.CompactPole

/-- The left extension costs at most another 4R/h in the
differentiation scale. In the region where the pole could occur
the actual globally smooth function is identically zero. -/
theorem kernel_safe_derivative (u:ℝ→ℝ) (h a b t R:ℝ) (n:ℕ)
    (hh:0<h) (hR:0≤R) (hu:ContDiff ℝ n u)
    (hU:∀ t≥1,u t=0)
    (hB:∀ j≤n,∀ x:ℝ, |iteratedDeriv j u x|≤R^j) :
    |iteratedDeriv n (kernelSafeCell u h a b) t|≤4*(n !:ℕ)*((5*R+2)/h)^n := by
  by_cases ht:t≤-h/2
  · by_cases ht':t < -h/2
    · have he:(kernelSafeCell u h a b)=ᶠ[nhds t] (fun _:ℝ=>0):=by
        filter_upwards [gt_mem_nhds ht'] with x hx
        exact kernel_safe_cell_zero_left u h a b x hh hU hx.le
      rw [he.iteratedDeriv_eq,iteratedDeriv_const]
      by_cases hn:n=0 <;> simp [hn] <;> positivity
    · have heq:t=-h/2:=by linarith
      -- By continuity, the same bound holds at the left boundary.
      have hc:Continuous (iteratedDeriv n (kernelSafeCell u h a b)) :=
        (kernel_safe_cell_smooth u h a b n hh hu hU).continuous_iteratedDeriv n le_rfl
      have hs:∀ x∈Set.Iio t,iteratedDeriv n (kernelSafeCell u h a b) x=0:=by
        intro x hx
        have hx':x < -h/2:=by rwa [←heq]
        have he:(kernelSafeCell u h a b)=ᶠ[nhds x] (fun _:ℝ=>0):=by
          filter_upwards [gt_mem_nhds hx'] with y hy
          exact kernel_safe_cell_zero_left u h a b y hh hU hy.le
        rw [he.iteratedDeriv_eq,iteratedDeriv_const]
        by_cases hn:n=0 <;> simp [hn]
      have hZ:iteratedDeriv n (kernelSafeCell u h a b) t=0:=by
        have ha: t∈closure (Set.Iio t):=by rw [closure_Iio]; exact Set.mem_Iic.mpr le_rfl
        exact (isClosed_eq hc continuous_const).closure_subset_iff.mpr hs ha
      rw [hZ,abs_zero]
      positivity
  · have ht':-h/2<t:=by linarith
    let f : ℝ→ℝ := fun x=>u (-4*x/h-1)
    let g : ℝ→ℝ := fun x=>(u (x/h+a)-u (x/h+b))*(1/(1+x/h))
    have hf:ContDiff ℝ n f:=hu.comp (by fun_prop)
    have hne:1+t/h≠0:=by
      have hT : -(1/2:ℝ)<t/h := (lt_div_iff₀ hh).2 (by linarith)
      linarith
    have hA:ContDiff ℝ n (fun x:ℝ=>u (x/h+a)):=hu.comp (by fun_prop)
    have hC:ContDiff ℝ n (fun x:ℝ=>u (x/h+b)):=hu.comp (by fun_prop)
    have hD:ContDiffAt ℝ n (fun x:ℝ=>1/(1+x/h)) t :=
      contDiffAt_const.div (contDiffAt_const.add (contDiffAt_id.div_const h)) hne
    have hg:ContDiffAt ℝ n g t:=(hA.contDiffAt.sub hC.contDiffAt).mul hD
    have hF:∀ j≤n, |iteratedDeriv j f t|≤1*(4*R/h)^j:=by
      intro j hj
      have he:=kernel_shift_cutoff_bound u (-4/h) (-1) R n hu hR hB j hj t
      have heq:f=(fun x=>u ((-4/h)*x+(-1))):=by funext; dsimp [f]; congr 1; ring
      rw [heq]
      have hb:|(-4/h:ℝ)| *R=4*R/h:=by rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by norm_num) hh.le)]; ring
      rw [hb] at he
      simpa using he
    have hG:∀ j≤n, |iteratedDeriv j g t|≤(4*(n !:ℕ))*((R+2)/h)^j:=by
      intro j hj
      have hu':ContDiff ℝ j u:=hu.of_le (by exact_mod_cast hj)
      refine (kernel_cell_actual_derivative u h R a b t j hh ht' hR hu' (fun i hi=>hB i (hi.trans hj))).trans ?_
      have hfac : (j !:ℝ)≤(n !:ℝ):=by exact_mod_cast Nat.factorial_le hj
      gcongr
    have he := kernel_leibniz_bound f g t 1 (4*(n !:ℕ)) (4*R/h) ((R+2)/h) n
      (by norm_num) (by positivity) (by positivity) (by positivity) hf.contDiffAt hg hF hG
    have hEq:kernelSafeCell u h a b=(fun x=>f x*g x):=by funext; unfold kernelSafeCell f g; ring
    rw [hEq]
    convert he using 1 <;> rw [show (5*R+2)/h=4*R/h+(R+2)/h by ring] <;> ring

#print axioms kernel_safe_derivative
end Erdos287.CompactPole
