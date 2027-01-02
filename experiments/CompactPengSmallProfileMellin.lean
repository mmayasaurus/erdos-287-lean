import CompactPengSmallProfile
import CompactPengKernelCutoffConstruction
import CompactPengKernelFourierSmallEnvelope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic
open MeasureTheory Set
open scoped FourierTransform Nat
namespace Erdos287.CompactPole
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def compactSmallMellin (u:ℝ→ℝ) (a s:ℝ) : ℂ :=
  ((2*Real.pi:ℝ):ℂ)⁻¹ * 𝓕 (fun t=>((Real.exp t*compactSmallProfile u a t:ℝ):ℂ)) (-s/(2*Real.pi))

/-- Rescaling to the exact Mellin normalization costs only a fixed
factor of eight per derivative. -/
theorem compact_small_mellin_decay (u:ℝ→ℝ) (a R s:ℝ) (n:ℕ)
    (ha:0<a) (ha':a≤1/2) (hR:0≤R) (hu:ContDiff ℝ n u)
    (hU:∀ j≤n,∀ x:ℝ,|iteratedDeriv j u x|≤R^j)
    (hEnd:∀ x≥1,u x=0) :
    (1+|s|)^n*‖compactSmallMellin u a s‖≤12*16^n*(1+5*R/a)^n := by
  let w:ℝ := -s/(2*Real.pi)
  have hp:0<2*Real.pi:=by positivity
  have hp1:1≤2*Real.pi:=by linarith [Real.pi_gt_three]
  have hp8:2*Real.pi≤8:=by linarith [Real.pi_lt_four]
  have hw:|s|=(2*Real.pi)*|w|:=by
    dsimp [w]
    rw [abs_div,abs_neg,abs_of_pos hp]
    field_simp
  have hb:1+|s|≤8*(1+|w|):=by rw [hw]; nlinarith [abs_nonneg w]
  let f:ℝ→ℂ := fun t=>((Real.exp t*compactSmallProfile u a t:ℝ):ℂ)
  have hM:‖compactSmallMellin u a s‖≤‖𝓕 f w‖:=by
    unfold compactSmallMellin
    change ‖((2*Real.pi:ℝ):ℂ)⁻¹ * 𝓕 f w‖≤_
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    calc
      _≤1*‖𝓕 f w‖:=mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hp1) (norm_nonneg _)
      _=_:=one_mul _
  have hfour:=compact_small_profile_fourier u a R w n ha ha' hR hu hU hEnd
  change (1+|w|)^n*‖𝓕 f w‖≤_ at hfour
  calc
    _≤(8*(1+|w|))^n*‖𝓕 f w‖:=by gcongr
    _=8^n*((1+|w|)^n*‖𝓕 f w‖):=by rw [mul_pow,mul_assoc]
    _≤8^n*(4*2^n*(3*(1+5*R/a)^n)):=mul_le_mul_of_nonneg_left hfour (by positivity)
    _=_:=by rw [show (16:ℝ)=8*2 by norm_num,mul_pow]; ring

/-- The actual normalized small-prime coefficient, at the smaller
sieve scale, meets the uniform Fourier envelope with a factor four
to spare for the weighted L1 estimate. -/
theorem compact_small_mellin_budget (k:ℕ) (hk:2000≤k) (a:ℝ)
    (ha:0<a) (ha':a≤1/2) (haLow:1/a≤(k:ℝ)^3) :
    let m:=60*k+60
    ∃ u:ℝ→ℝ, ContDiff ℝ m u ∧ (∀ t≤0,u t=1) ∧ (∀ t≥1,u t=0) ∧
      ∀ s:ℝ, 4*((1+|s|)^m*‖compactSmallMellin u a s‖)≤(2:ℝ)^(k^3) := by
  let m:=60*k+60
  obtain ⟨u,hu,_,_,_,h0,h1,hD⟩:=kernel_construct_cutoff m
  refine ⟨u,hu,h0,h1,?_⟩
  intro s
  have h:=compact_small_mellin_decay u a (2*(m+1:ℕ)) s m ha ha' (by positivity) hu hD h1
  have hbase:1+5*(2*(m+1:ℕ):ℝ)/a≤(k:ℝ)^6:=by
    have hm:m+1≤k^2:=by dsimp [m];nlinarith
    have hm':(m+1:ℕ)≤(k:ℝ)^2:=by exact_mod_cast hm
    have hmul:5*(2*(m+1:ℕ):ℝ)/a≤10*(k:ℝ)^5:=by
      calc
        _=10*(m+1:ℕ)*(1/a):=by ring
        _≤10*(k:ℝ)^2*(k:ℝ)^3:=by gcongr
        _=_:=by ring
    have hk':(2000:ℝ)≤k:=by exact_mod_cast hk
    have hpow:1≤(k:ℝ)^5:=one_le_pow₀ (by linarith)
    nlinarith [mul_nonneg (show 0≤(k:ℝ)-11 by linarith) (show 0≤(k:ℝ)^5 by positivity)]
  have hk48:(48:ℝ)≤k:=by exact_mod_cast (show 48≤k by omega)
  have hk16:(16:ℝ)≤k:=by exact_mod_cast (show 16≤k by omega)
  have hexp:1+m+6*m≤k*k:=by dsimp [m];nlinarith
  have hKaux (j:ℕ):j≤2^j:=by
    induction j with
    | zero=>simp
    | succ j ih =>
      have hp:0<2^j:=by positivity
      rw [pow_succ]
      omega
  have hK:(k:ℝ)≤(2:ℝ)^k:=by exact_mod_cast hKaux k
  calc
    _≤4*(12*16^m*(1+5*(2*(m+1:ℕ):ℝ)/a)^m):=mul_le_mul_of_nonneg_left h (by norm_num)
    _=48*16^m*(1+5*(2*(m+1:ℕ):ℝ)/a)^m:=by ring
    _≤(k:ℝ)*(k:ℝ)^m*((k:ℝ)^6)^m:=by gcongr
    _=(k:ℝ)^(1+m+6*m):=by simp only [pow_mul,pow_add,pow_one]
    _≤(k:ℝ)^(k*k):=pow_le_pow_right₀ (by linarith [hk48]) hexp
    _≤((2:ℝ)^k)^(k*k):=pow_le_pow_left₀ (by positivity) hK _
    _=_:=by rw [←pow_mul]; congr 1; ring

#print axioms compact_small_mellin_decay
#print axioms compact_small_mellin_budget
end Erdos287.CompactPole
