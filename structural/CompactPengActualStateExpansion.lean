import CompactPengCappedStateFubini
import CompactPengActualJointIntegrable
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter Erdos287.ZeroMomentMellin Erdos287.SinglePrimeMoment Erdos287.BFMCoefficients Erdos287.EulerFactors
set_option maxHeartbeats 1000000
/-- Explicit state-sum expansion of the actual joint Euler integral.
The uniform tuple majorant justifies exchanging the sum and integral. -/
theorem compact_joint_state_integral {k n U D y:ℕ} (e:(Fin 2⊕Fin n)≃Fin k) {N:ℝ} (hN:1<N)
    (f:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k)) (g:ℝ→ℂ)
    (hK:Integrable (compactAugPairDensity k f A g)) :
    (∫ z,compactJointEulerIntegrand e U D y N f A g z) =
      ((preSievedPrimeProduct y (preSieveModulus U D):ℂ)⁻¹*frozenPrimeProduct U D^n*(Real.log N:ℂ)^n)*
      ∑' a:PrimeDecoration k (preSieveModulus U D),∫ z:CompactAugCoord k,
        compactAugPairDensity k f A g z * decorationProduct
          (fun (p:OutsidePrime (preSieveModulus U D)) v=>markedCappedStateWeight N y (e (.inl 0)) (e (.inl 1)) p v
            (compactExpandedFrequency e z.1.1 z.2.1) (compactExpandedFrequency e z.1.2 z.2.2)) a :=by
  let W:=preSieveModulus U D
  let s:CompactAugCoord k→Fin k→ℝ:=fun z=>compactExpandedFrequency e z.1.1 z.2.1
  let t:CompactAugCoord k→Fin k→ℝ:=fun z=>compactExpandedFrequency e z.1.2 z.2.2
  let w:PrimeDecoration k W→CompactAugCoord k→ℂ:=fun a z=>decorationProduct
    (fun (p:OutsidePrime W) v=>markedCappedStateWeight N y (e (.inl 0)) (e (.inl 1)) p v (s z) (t z)) a
  let C:PrimeDecoration k W→ℝ:=fun a=>tupleTotientMajorant k (Real.log N)⁻¹ (assemble a)
  have hs:Continuous s:=(compactExpandedFrequency_continuous e).comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
  have ht:Continuous t:=(compactExpandedFrequency_continuous e).comp ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
  have hw (a:PrimeDecoration k W):AEStronglyMeasurable (w a) volume:=by
    unfold w decorationProduct
    exact (continuous_finsetProd _ (fun (p:OutsidePrime W) _=>(compact_marked_capped_state_continuous N y (e (.inl 0)) (e (.inl 1)) p (a p)).comp (hs.prodMk ht))).aestronglyMeasurable
  have hC:Summable C:=(tupleTotientMajorant_summable k (inv_pos.mpr (Real.log_pos hN))).comp_injective assemble_injective
  have h0(a:PrimeDecoration k W):0≤C a:=tupleTotientMajorant_nonneg _ _ _
  have hB(a:PrimeDecoration k W):∀ᵐ z ∂volume,‖w a z‖≤C a:=Eventually.of_forall fun z=>
    (markedCapped_products_norm_le N y (e (.inl 0)) (e (.inl 1)) a (s z) (t z)).trans (totientStateWeight_products_norm_le hN a (s z) (t z))
  letI : Countable (PrimeDecoration k W):=Function.Injective.countable assemble_injective
  have hprod(z:CompactAugCoord k):(∏' p:OutsidePrime W,markedCappedPrimeFactor N y (e (.inl 0)) (e (.inl 1)) p (s z) (t z))=∑' a,w a z:=by
    simp_rw [←markedCappedStateWeight_sum]
    exact (hasProd_state_sums (fun (p:OutsidePrime W) v=>markedCappedStateWeight N y (e (.inl 0)) (e (.inl 1)) p v (s z) (t z)) (fun p=>markedCappedStateWeight_zero N y (e (.inl 0)) (e (.inl 1)) p (s z) (t z))
      (markedCapped_products_summable hN y (e (.inl 0)) (e (.inl 1)) (s z) (t z))).tprod_eq
  have he:compactJointEulerIntegrand e U D y N f A g=fun z=>
      ((preSievedPrimeProduct y W:ℂ)⁻¹*frozenPrimeProduct U D^n*(Real.log N:ℂ)^n)*(compactAugPairDensity k f A g z*(∑' a,w a z)):=by
    funext z;unfold compactJointEulerIntegrand;change _*_* (∏' p:OutsidePrime W,markedCappedPrimeFactor N y _ _ p (s z) (t z))=_
    rw [hprod];ring
  rw [he,integral_const_mul,compact_decoration_fubini volume _ hK w hw C hC h0 hB]
#print axioms compact_joint_state_integral
end
end Erdos287.CompactPole
