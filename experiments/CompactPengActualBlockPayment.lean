import CompactPengActualBlockDivisor
import CompactPengSpectralConstant
namespace Erdos287.CompactPole
set_option maxHeartbeats 0
set_option maxRecDepth 50000
/-- Taking the actual spectral constant and the proved divisor envelope in
the classical three-term factor removes both separate numerical budgets
at the proposed reduced scale. The spectral/analytic inequality itself is
not asserted here. -/
theorem compact_peng_actual_block_payment (k:ℕ) (x U V C D Q Y e:ℝ)
    (hk:10^6≤k)
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x)
    (hU:1≤U) (hV:1≤V) (hC:1≤C) (hD:1≤D) (hQ:1≤Q)
    (hY:1≤Y) (he0:0≤e) (he1:e≤1)
    (hUX:U≤x^3) (hVX:V≤x^3) (hCX:C≤x^3) (hQX:Q≤x^3) (hYX:Y≤x^3) :
    (∀ l:ℕ+, U*V≤(l:ℝ) → (l:ℝ)≤4*(U*V) →
      ((l:ℕ).divisors.card:ℝ)≤x^(1/(10:ℝ)^18)) ∧
    compactBlockFactor x U V Q (x^(1/(10:ℝ)^18)) Y compactSpectralConstant
       (1/(10:ℝ)^15) (compactRoundIndex (compactCompletionHeight e x V C D))
       ≤ x^(30/(10:ℝ)^15+11/(10:ℝ)^18) := by
  have hx0:0<x:=lt_of_lt_of_le (by positivity) hx
  have hx1:1≤x:=by linarith only [compact_peng_inner_ge k x (by omega) hx]
  have hF:1≤x^(1/(10:ℝ)^18):=Real.one_le_rpow hx1 (by positivity)
  have hS:1≤compactSpectralConstant:=by
    unfold compactSpectralConstant
    exact Real.one_le_rpow (by norm_num) (by positivity)
  refine ⟨compact_peng_actual_block_divisor k x U V (by omega) hx hU hV hUX hVX,?_⟩
  have hB:=compact_peng_block_factor k x U V C D Q (x^(1/(10:ℝ)^18)) Y
    compactSpectralConstant (1/(10:ℝ)^15) e (by omega) hx hU hV hC hD hQ hF hY hS
    (by positivity) he0 he1 hUX hVX hCX hQX hYX (le_refl _)
  apply hB.trans
  calc
    _≤x^(1/(10:ℝ)^18)*x^(30*(1/(10:ℝ)^15)+10/(10:ℝ)^18):=
      mul_le_mul_of_nonneg_right (compact_peng_actual_spectral_payment k x hk hx) (by positivity)
    _=_:=by rw [←Real.rpow_add hx0];congr 1;ring
#print axioms compact_peng_actual_block_payment
end Erdos287.CompactPole
