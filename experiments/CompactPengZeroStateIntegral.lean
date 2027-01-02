import CompactPengZeroStateFactor
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter Erdos287.ZeroMomentMellin Erdos287.EulerFactors Erdos287.BFMCoefficients
set_option maxHeartbeats 1000000

def compactZeroEuler {k U D:ℕ} (N:ℝ) (s t:Fin k→ℝ):ℂ:=
  ∏' p:OutsidePrime (preSieveModulus U D),primeLocalFactor p (p:ℝ) (fun i=>mellinShift N (s i)) (fun i=>mellinShift N (t i))

theorem compact_zero_euler_expansion {k U D:ℕ} {N:ℝ} (hN:1<N) (s t:Fin k→ℝ):
    compactZeroEuler (U:=U) (D:=D) N s t=
    ∑' a:PrimeDecoration k (preSieveModulus U D),decorationProduct (fun (p:OutsidePrime (preSieveModulus U D)) v=>stateWeight N p v s t) a:=by
  unfold compactZeroEuler
  have h (p:OutsidePrime (preSieveModulus U D)):=compact_zero_state_sum p.property.1 N s t
  simp_rw [←h]
  exact (hasProd_state_sums (fun (p:OutsidePrime (preSieveModulus U D)) v=>stateWeight N p v s t)
    (fun _=>rfl) (compact_zero_state_summable hN s t)).tprod_eq

theorem compact_zero_state_continuous {k:ℕ} (N:ℝ) (p:ℕ) (v:PrimeState k):
    Continuous (fun z:(Fin k→ℝ)×(Fin k→ℝ)=>stateWeight N p v z.1 z.2):=by
  have h:= (compact_state_numerator_continuous N p v).div_const (p:ℂ)
  cases v <;> first | exact continuous_const | exact h

/-- Domination by the totient majorant suffices to exchange the actual
unmarked Euler product with the integral. -/
theorem compact_zero_state_integral {k U D:ℕ} {N:ℝ} (hN:1<N)
    (F:((Fin k→ℝ)×(Fin k→ℝ))→ℂ) (hF:Integrable F):
    (∫ z,F z*compactZeroEuler (U:=U) (D:=D) N z.1 z.2)=
      ∑' a:PrimeDecoration k (preSieveModulus U D),∫ z:((Fin k→ℝ)×(Fin k→ℝ)),F z*
        decorationProduct (fun (p:OutsidePrime (preSieveModulus U D)) v=>stateWeight N p v z.1 z.2) a:=by
  let W:=preSieveModulus U D
  let w:PrimeDecoration k W→((Fin k→ℝ)×(Fin k→ℝ))→ℂ:=fun a z=>
    decorationProduct (fun (p:OutsidePrime W) v=>stateWeight N p v z.1 z.2) a
  let C:PrimeDecoration k W→ℝ:=fun a=>tupleTotientMajorant k (Real.log N)⁻¹ (assemble a)
  have hw (a:PrimeDecoration k W):AEStronglyMeasurable (w a) volume:=by
    unfold w decorationProduct
    exact (continuous_finsetProd _ fun (p:OutsidePrime W) _=>compact_zero_state_continuous N p (a p)).aestronglyMeasurable
  have hC:Summable C:=(tupleTotientMajorant_summable k (inv_pos.mpr (Real.log_pos hN))).comp_injective assemble_injective
  have h0(a:PrimeDecoration k W):0≤C a:=tupleTotientMajorant_nonneg _ _ _
  have hB(a:PrimeDecoration k W):∀ᵐ z ∂volume,‖w a z‖≤C a:=Eventually.of_forall fun z=>
    (compact_zero_state_norm_le_totient N a z.1 z.2).trans (totientStateWeight_products_norm_le hN a z.1 z.2)
  letI : Countable (PrimeDecoration k W):=Function.Injective.countable assemble_injective
  simp_rw [compact_zero_euler_expansion hN]
  exact compact_decoration_fubini volume F hF w hw C hC h0 hB
#print axioms compact_zero_euler_expansion
#print axioms compact_zero_state_integral
end
end Erdos287.CompactPole
