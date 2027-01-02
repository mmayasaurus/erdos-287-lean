import CompactPengKernelAllCellBudget
import CompactPengKernelAbsoluteJL
import Mathlib.Tactic
open scoped FourierTransform Nat
namespace Erdos287.CompactPole

/-- A single choice of smooth cutoff simultaneously satisfies all
three actual integral estimates and the uniform Fourier envelope.
No analytic statement about primes is included here. -/
theorem tightened_kernel_all_properties (n:ℕ) (δ:ℝ)
    (hk:10^20≤(n+1:ℝ)) (hd:1/1000000≤δ) (hd1:δ≤1)
    (hl:8000000<Real.log (n+1:ℝ)) :
    let k:ℝ:=n+1
    let h:ℝ:=(99/100)*δ/(k*Real.log k)
    let m:=60*(n+1)+60
    let T:=k*h*(Real.log k)^2/(1-k⁻¹)
    ∃ u:ℝ→ℝ, ContDiff ℝ m u ∧ Antitone u ∧
      (∀ t,0≤u t) ∧ (∀ t,u t≤1) ∧ (∀ t≤0,u t=1) ∧ (∀ t≥1,u t=0) ∧
      (∀ a c b:ℝ, b≤1 → 1≤b/h+a → 1≤b/h+c → ∀ w:ℝ,
        let f:=kernelSafeCell u h a c
        let F:ℝ→ℝ:=fun t=>Real.exp t*kernelExtPrimitive f u h b t
        (1+|w|)^m*‖𝓕 (fun t=>((F t:ℝ):ℂ)) w‖≤(2:ℝ)^((n+1)^3)) ∧
      ((1-1/10^7)*T≤k*scaledMoment n 1 n u h δ/scaledMoment (n+1) 0 n u h δ) ∧
      (scaledMoment (n-1) 2 n u h δ/scaledMoment (n+1) 0 n u h δ≤(1+1/10^7)*(T/k)^2) ∧
      (∀ p r:ℕ, r≤2 → p+r=n+1 →
        ((k^(n+1))⁻¹)^4<scaledMoment p r n u h δ) := by
  have hk':10^20≤((n+1:ℕ):ℝ):=by exact_mod_cast hk
  have hl':8000000<Real.log ((n+1:ℕ):ℝ):=by push_cast;exact hl
  obtain ⟨u,hu,ha,h0,h1,hL,hU,hF⟩:=tightened_kernel_all_cell_fourier_exists (n+1) δ hk' hd hd1 hl'
  have hR:=tightened_kernel_ratios n u δ (by linarith) (by linarith) hl ha h0 h1 hL hU
  refine ⟨u,hu,ha,h0,h1,hL,hU,?_,hR.2.1,hR.2.2,?_⟩
  · simpa only [Nat.cast_add,Nat.cast_one] using hF
  · intro p r hr hp
    exact tightened_abs_all p r n u δ hk hd hl hr hp ha h0 h1 hL hU

#print axioms tightened_kernel_all_properties
end Erdos287.CompactPole
