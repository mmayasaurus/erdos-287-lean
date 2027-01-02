import CompactPengActualBlockPayment
namespace Erdos287.CompactPole

/-- The actual three-term block and fixed spectral payments leave
substantially more than the required quarter saving under the same
coefficient loss budget as Peng's ErrorPowers.lean. -/
theorem compact_peng_actual_relative_saving (x:ℝ) (hx:1≤x) :
    x^(-(1/(10:ℝ)^7)/2 + 30/(10:ℝ)^15 + 11/(10:ℝ)^18 +
       (1000/(10:ℝ)^15+150/(10:ℝ)^18)) ≤
    x^(-(1/(10:ℝ)^7)/4) := by
  exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)

/-- An abstract coefficient with Peng's legacy power bound can be combined
with the newly checked block factor without paying the spectral constant
twice. The analytic estimate that supplies the coefficient is separate. -/
theorem compact_peng_actual_block_relative (k:ℕ) (x U V C D Q Y e A:ℝ)
    (hk:10^6≤k)
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x)
    (hU:1≤U) (hV:1≤V) (hC:1≤C) (hD:1≤D) (hQ:1≤Q)
    (hY:1≤Y) (he0:0≤e) (he1:e≤1)
    (hUX:U≤x^3) (hVX:V≤x^3) (hCX:C≤x^3) (hQX:Q≤x^3) (hYX:Y≤x^3)
    (hA0:0≤A) (hA:A≤x^(-(1/(10:ℝ)^7)/2+1000/(10:ℝ)^15+150/(10:ℝ)^18)) :
    compactBlockFactor x U V Q (x^(1/(10:ℝ)^18)) Y compactSpectralConstant
       (1/(10:ℝ)^15) (compactRoundIndex (compactCompletionHeight e x V C D))*A
       ≤ x^(-(1/(10:ℝ)^7)/4) := by
  have hx0:0<x:=lt_of_lt_of_le (by positivity) hx
  have hx1:1≤x:=by linarith only [compact_peng_inner_ge k x (by omega) hx]
  have hB:=
    (compact_peng_actual_block_payment k x U V C D Q Y e hk hx
      hU hV hC hD hQ hY he0 he1 hUX hVX hCX hQX hYX).2
  apply (mul_le_mul hB hA hA0 (Real.rpow_nonneg hx0.le _)).trans
  rw [←Real.rpow_add hx0]
  apply Real.rpow_le_rpow_of_exponent_le hx1
  norm_num
#print axioms compact_peng_actual_relative_saving
#print axioms compact_peng_actual_block_relative
end Erdos287.CompactPole
