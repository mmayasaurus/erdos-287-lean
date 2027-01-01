import CompactPengKernelComplexTransfer
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
open MeasureTheory Set
open scoped FourierTransform Interval Nat
namespace Erdos287.CompactPole

/-- Given a globally regularized integrand supported on the right
by b≤1 and a cutoff as constructed above, the Fourier transform of
the extended primitive multiplied by exp(t) has a quantitative
polynomial-decay envelope. The integrand's derivative cap remains
an explicit input to this transfer theorem. -/
theorem kernel_actual_fourier_transfer (f u:ℝ→ℝ) (h b A R S:ℝ) (n:ℕ) (w:ℝ)
    (hh:0<h) (hh1:h≤2) (hb:b≤1) (hA:0≤A) (hR:1≤R) (hS:0≤S)
    (hf:ContDiff ℝ n f) (hu:ContDiff ℝ n u)
    (hF:∀ j≤n,∀ x:ℝ, |iteratedDeriv j f x|≤A*R^j)
    (hEnd:∀ x≥b,f x=0)
    (hU:∀ j≤n,∀ x:ℝ, |iteratedDeriv j u x|≤S^j)
    (hUL:∀ x≥1,u x=0) :
    let F:ℝ→ℝ:=fun t=>Real.exp t*kernelExtPrimitive f u h b t
    (1+|w|)^n*‖𝓕 (fun t=>((F t:ℝ):ℂ)) w‖≤4*2^n*(6*A*(1+4*S/h+R)^n) := by
  let P:ℝ→ℝ:=kernelExtPrimitive f u h b
  let F:ℝ→ℝ:=fun t=>Real.exp t*P t
  have hcP:ContDiff ℝ n P:=kernel_ext_primitive_smooth f u h b n hf hu
  have hcF:ContDiff ℝ n F:=Real.contDiff_exp.mul hcP
  have hsP:tsupport P⊆Icc (-h/2) b:=kernel_ext_primitive_support f u h b hh hUL hEnd
  have hsF:tsupport F⊆Icc (-h/2) b:=by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    apply hsP
    apply subset_closure
    intro hZ
    apply ht
    change Real.exp t*P t=0
    simp [hZ]
  have hsF':tsupport F⊆Icc (-1:ℝ) 1:=hsF.trans (Icc_subset_Icc (by linarith) hb)
  let D:=6*A*(1+4*S/h+R)^n
  have hbase:1≤1+4*S/h+R:=by linarith [show 0≤4*S/h by positivity]
  have hD:0≤D:=by positivity
  have hFB:∀ j≤n,∀ t∈Icc (-1:ℝ) 1, |iteratedDeriv j F t|≤D:=by
    intro j hj t ht
    by_cases hT:t∈Icc (-h/2) b
    · have hPBound:∀ i≤j,|iteratedDeriv i P t|≤(2*A)*(4*S/h+R)^i:=by
        intro i hi
        exact kernel_ext_primitive_bound f u h b t A R S i hh hT.1 hT.2 (by linarith [ht.1]) hA hR hS
          (hf.of_le (by exact_mod_cast (hi.trans hj))) (hu.of_le (by exact_mod_cast (hi.trans hj)))
          (fun r hr=>hF r (hr.trans (hi.trans hj))) (fun r hr=>hU r (hr.trans (hi.trans hj)))
      have he:=kernel_exp_derivative_bound P t (2*A) (4*S/h+R) j (by positivity) (by positivity)
        (hcP.contDiffAt.of_le (by exact_mod_cast hj)) hPBound
      have hE:Real.exp t≤3:=(Real.exp_le_exp.mpr ht.2).trans Real.exp_one_lt_three.le
      calc
        _ ≤ Real.exp t*(2*A)*(1+(4*S/h+R))^j:=he
        _ ≤ 3*(2*A)*(1+(4*S/h+R))^j := by gcongr
        _ = 6*A*(1+4*S/h+R)^j := by ring
        _ ≤ D := by unfold D; gcongr
    · have hnot:t∉tsupport F:=fun ht' => hT (hsF ht')
      have he:F=ᶠ[nhds t] (fun _:ℝ=>0):=notMem_tsupport_iff_eventuallyEq.mp hnot
      rw [he.iteratedDeriv_eq,iteratedDeriv_const]
      by_cases hj0:j=0 <;> simp [hj0,hD]
  exact kernel_real_compact_fourier F n w D hcF hsF' hD
    (fun t ht=>by simpa using hFB 0 (by omega) t ht) (hFB n le_rfl)

#print axioms kernel_actual_fourier_transfer
end Erdos287.CompactPole
