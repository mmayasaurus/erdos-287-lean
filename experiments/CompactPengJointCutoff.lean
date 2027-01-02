import CompactPengSharedCutoff
open scoped FourierTransform Nat
namespace Erdos287.CompactPole
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
/-- Actual cutoff and regularized-cell Fourier envelope, uniform
across the tensor partition cells. The pointwise expression in the
original positive orthant is preserved. -/
theorem tightened_kernel_and_aux_fourier_exists (k:ℕ) (δ:ℝ)
    (hk:10^20≤(k:ℝ)) (hd:1/1000000≤δ) (hd1:δ≤1)
    (hl:8000000<Real.log (k:ℝ)) (a:ℝ) (ha:0<a) (ha':a≤1/2) (haLow:1/a≤(k:ℝ)^3) :
    let h:ℝ := (99/100)*δ/((k:ℝ)*Real.log (k:ℝ))
    let m:=60*k+60
    ∃ u:ℝ→ℝ, ContDiff ℝ m u ∧ Antitone u ∧
      (∀ t,0≤u t) ∧ (∀ t,u t≤1) ∧ (∀ t≤0,u t=1) ∧ (∀ t≥1,u t=0) ∧
      (∀ s:ℝ, 4*((1+|s|)^m*‖compactSmallMellin u a s‖)≤(2:ℝ)^(k^3)) ∧
      (∀ a c b:ℝ, b≤1 → 1≤b/h+a → 1≤b/h+c → ∀ w:ℝ,
        let f:=kernelSafeCell u h a c
        let F:ℝ→ℝ:=fun t=>Real.exp t*kernelExtPrimitive f u h b t
        (1+|w|)^m*‖𝓕 (fun t=>((F t:ℝ):ℂ)) w‖≤(2:ℝ)^(k^3)) := by
  let x:ℝ:=k
  let h:ℝ := (99/100)*δ/(x*Real.log x)
  let m:=60*k+60
  let R:ℝ:=2*(m+1:ℕ)
  have hx:0<x:=by linarith
  have he:0<Real.log x:=by linarith [hl]
  have hδ:0<δ:=by linarith
  have hh:0<h:=by positivity
  have hh1:h≤1:=by
    unfold h
    apply (div_le_iff₀ (mul_pos hx he)).2
    have hM:1≤x*Real.log x:=by nlinarith [mul_nonneg (show 0≤x-1 by linarith) (show 0≤Real.log x-1 by linarith [hl])]
    linarith
  have hR:0≤R:=by positivity
  have hscale:1≤(5*R+2)/h:=by
    apply (le_div_iff₀ hh).2
    linarith
  have hI := (tightened_derivative_budget k δ hk hd hl).1
  have hkN:2000≤k:=by exact_mod_cast (show (2000:ℝ)≤k by linarith)
  have hN := kernel_small_envelope_nat k hkN
  change 96*2^m*(m !)*(1+(18*(m+1)+2)*k^3)^m≤2^(k^3) at hN
  have hC:(96:ℝ)*2^m*(m !:ℕ)*(1+(18*(m+1:ℕ)+2)*x^3)^m≤(2:ℝ)^(k^3):=by
    have hcast:=(Nat.cast_le (α:=ℝ)).2 hN
    push_cast at hcast
    push_cast
    change (96:ℝ)*2^m*(m !:ℕ)*(1+(18*((m:ℝ)+1)+2)*(k:ℝ)^3)^m≤(2:ℝ)^(k^3)
    exact hcast
  obtain ⟨u,hu,hanti,h0,h1,hL,hU,hD⟩:=kernel_construct_cutoff m
  refine ⟨u,hu,hanti,h0,h1,hL,hU,?_,?_⟩
  · apply compact_small_mellin_budget_same k hkN a u ha ha' haLow hu hU
    simpa [m, Nat.cast_add, Nat.cast_one] using hD
  ·
    intro a c b hb hab hcb w
    change 1≤b/h+a at hab
    change 1≤b/h+c at hcb
    have he:=kernel_two_shift_fourier u h a c b R m w hh (by linarith) hb hR hscale hab hcb hu hU hD
    have hbase:1+(9*R+2)/h≤1+(18*(m+1:ℕ)+2)*x^3:=by
      rw [div_eq_mul_inv]
      have hE:9*R+2=18*(m+1:ℕ)+2:=by dsimp [R];ring
      rw [hE]
      gcongr
    exact he.trans ((by gcongr : (96:ℝ)*2^m*(m !:ℕ)*(1+(9*R+2)/h)^m≤_).trans hC)


#print axioms tightened_kernel_and_aux_fourier_exists
end Erdos287.CompactPole
