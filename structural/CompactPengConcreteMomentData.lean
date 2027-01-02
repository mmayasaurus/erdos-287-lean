import CompactPengActualPoleErrorJoin
import CompactPengConcreteRawEnvelope
import CompactPengSharedCutoffMass
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
open scoped FourierTransform Nat
set_option maxHeartbeats 1000000
/-- The actual regularized cell density meets the angular Fourier bound
and is continuous, from the same raw cutoff bound used for physical inversion. -/
theorem compact_joint_cell_density_data (n:ℕ) (u:ℝ→ℝ) (h:ℝ) (hn:1998≤n)
    (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hInv:h⁻¹≤(n+2:ℝ)^3)
    (hu:ContDiff ℝ (60*(n+2)+60:ℕ) u) (hU:∀ x≥1,u x=0)
    (hD:∀ j≤60*(n+2)+60,∀ x:ℝ,|iteratedDeriv j u x|≤(2*(60*(n+2)+61:ℕ):ℝ)^j) :
    (∀ (j:Fin (n+2)) w,(1+|w|)^(60*(n+2)+60)*‖𝓕 (fun t:ℝ=>((Real.exp t*kernelExtPrimitive (compactPhysicalCell u h j) u h 1 t:ℝ):ℂ)) w‖≤compactRawConstant (n+2)) ∧
    (∀ i j,Continuous (compactJointCellDensity n u h i j)) ∧
    (∀ i j s,(1+|s|)^(60*(n+2)+60)*‖compactJointCellDensity n u h i j s‖≤(2:ℝ)^((n+2)^3)) :=by
  have hh2:h≤2:=by nlinarith [mul_nonneg (show 0≤(n:ℝ) by positivity) hh.le]
  have hcap':((n+2:ℕ):ℝ)*h≤1:=by simpa only [Nat.cast_add,Nat.cast_ofNat] using hcap
  have hraw (j:Fin (n+2)) w: (1+|w|)^(60*(n+2)+60)*‖𝓕 (fun t:ℝ=>((Real.exp t*kernelExtPrimitive (compactPhysicalCell u h j) u h 1 t:ℝ):ℂ)) w‖≤compactRawConstant (n+2):=by
    obtain ⟨ha,hb⟩:=compact_cell_shifts_endpoint (n+2) h hh j hcap'
    exact compact_raw_cell_bound (n+2) u h (compactCellA j) (compactCellC j) 1 hh hh2 (by simpa only [Nat.cast_add,Nat.cast_ofNat] using hInv) le_rfl ha hb hu hU hD w
  refine ⟨hraw,?_,?_⟩
  · intro i j
    let f:=compactPhysicalCell u h j
    let P:ℝ→ℂ:=fun t=>((kernelExtPrimitive f u h 1 t:ℝ):ℂ)
    let F:ℝ→ℂ:=fun t=>(Real.exp t:ℂ)*P t
    have hf:Continuous f:=(kernel_safe_cell_smooth u h _ _ 0 hh (contDiff_zero.mpr hu.continuous) hU).continuous
    have hp:Continuous P:=Complex.continuous_ofReal.comp ((kernel_ext_primitive_smooth f u h 1 0 (contDiff_zero.mpr hf) (contDiff_zero.mpr hu.continuous)).continuous)
    obtain ⟨ha,hb⟩:=compact_cell_shifts_endpoint (n+2) h hh j hcap'
    have hEnd:=compact_safe_cell_end u h (compactCellA j) (compactCellC j) 1 hh hU ha hb
    have hsup:tsupport F⊆Set.Icc (-h/2) 1:=by
      apply closure_minimal _ isClosed_Icc
      intro t ht
      by_contra hn'
      have hz:kernelExtPrimitive f u h 1 t=0:=image_eq_zero_of_notMem_tsupport (fun H=>hn' (kernel_ext_primitive_support f u h 1 hh hU hEnd H))
      exact ht (by simp [F,P,hz])
    have hc:Continuous F:=by unfold F;fun_prop
    have hi:Integrable F:=hc.integrable_of_hasCompactSupport (isCompact_Icc.of_isClosed_subset isClosed_closure hsup)
    have hF:Continuous (𝓕 F):=VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hi
    change Continuous (compactPrimitiveMellin P)
    unfold compactPrimitiveMellin
    exact continuous_const.mul (hF.comp (by fun_prop))
  · intro i j s
    let P:ℝ→ℂ:=fun t=>((kernelExtPrimitive (compactPhysicalCell u h j) u h 1 t:ℝ):ℂ)
    have hB := compact_primitive_mellin_envelope P (60*(n+2)+60) (compactRawConstant (n+2))
      (fun w=>by simpa only [P,Complex.ofReal_mul] using hraw j w) s
    exact hB.trans (compact_raw_constant_payment (n+2) (by omega))
#print axioms compact_joint_cell_density_data
end
end Erdos287.CompactPole
