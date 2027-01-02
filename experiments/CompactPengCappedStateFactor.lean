import CompactPengCappedStateCoeff
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p
/-- The state weight separates into two Mellin factors and the exact lcm-totient denominator. -/
theorem compact_totient_factorized {k W:ℕ} (N:ℝ) (a:PrimeDecoration k W)
    (s t:Fin k→ℝ) :
    decorationProduct (fun (p:OutsidePrime W) v=>totientStateWeight N p v s t) a =
      divisorMellinFactor N (assemble a).1 s * divisorMellinFactor N (assemble a).2 t /
        ∏ i, ((Nat.lcm ((assemble a).1 i) ((assemble a).2 i)).totient:ℂ) :=by
  rw [totientStateWeight_assemble_product]
  unfold coordinateTotientTerm divisorMellinFactor
  rw [Finset.prod_div_distrib,Finset.prod_mul_distrib]

/-- Reorder the four product coordinates without changing volume. -/
theorem compact_aug_swap_integral {k:ℕ} (F G:((Fin k→ℝ)×ℝ)→ℂ) :
    (∫ z:CompactAugCoord k,F (z.1.1,z.2.1)*G (z.1.2,z.2.2)) =
      (∫ x,F x)*(∫ x,G x) :=by
  let X:=Fin k→ℝ
  let A : ((X×X)×(ℝ×ℝ))≃ᵐ X×(X×(ℝ×ℝ)) := MeasurableEquiv.prodAssoc
  let B : (X×(X×(ℝ×ℝ)))≃ᵐ X×((X×ℝ)×ℝ) :=
    (MeasurableEquiv.refl X).prodCongr MeasurableEquiv.prodAssoc.symm
  let C : (X×((X×ℝ)×ℝ))≃ᵐ X×((ℝ×X)×ℝ) :=
    (MeasurableEquiv.refl X).prodCongr (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl ℝ))
  let D : (X×((ℝ×X)×ℝ))≃ᵐ X×(ℝ×(X×ℝ)) :=
    (MeasurableEquiv.refl X).prodCongr MeasurableEquiv.prodAssoc
  let E : (X×(ℝ×(X×ℝ)))≃ᵐ (X×ℝ)×(X×ℝ) := MeasurableEquiv.prodAssoc.symm
  have hA:MeasurePreserving A volume volume:=volume_preserving_prodAssoc
  have hB:MeasurePreserving B volume volume:=
    (MeasurePreserving.id volume).prod (MeasurePreserving.symm MeasurableEquiv.prodAssoc volume_preserving_prodAssoc)
  have hC:MeasurePreserving C volume volume:=
    (MeasurePreserving.id volume).prod ((Measure.measurePreserving_swap (μ:=(volume:Measure X)) (ν:=(volume:Measure ℝ))).prod (MeasurePreserving.id volume))
  have hD:MeasurePreserving D volume volume:=
    (MeasurePreserving.id volume).prod volume_preserving_prodAssoc
  have hE:MeasurePreserving E volume volume:=MeasurePreserving.symm MeasurableEquiv.prodAssoc volume_preserving_prodAssoc
  let H:=(((A.trans B).trans C).trans D).trans E
  have hH:MeasurePreserving H volume volume:=hE.comp (hD.comp (hC.comp (hB.comp hA)))
  let K:((X×ℝ)×(X×ℝ))→ℂ:=fun z=>F z.1*G z.2
  calc
    _ = ∫ z:CompactAugCoord k,K (H z) := by rfl
    _ = ∫ z,K z := hH.integral_comp' K
    _ = _ := integral_prod_mul F G

def compactMarkedCoeff {k n:ℕ} (e:(Fin 2⊕Fin n)≃Fin k) (N:ℝ)
    (f:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k)) (g:ℝ→ℂ) (d:Fin k→ℕ) : ℂ :=
  ∫ z:(Fin k→ℝ)×ℝ,compactTensorDensity k f A z.1*g z.2*
    divisorMellinFactor N d (compactExpandedFrequency e z.1 z.2)

theorem compact_capped_integrand_factor {k n W:ℕ} (e:(Fin 2⊕Fin n)≃Fin k) (N:ℝ) (y:ℕ)
    (f:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k)) (g:ℝ→ℂ) (a:PrimeDecoration k W) :
    (∫ z:CompactAugCoord k,compactAugPairDensity k f A g z *
      decorationProduct (fun (p:OutsidePrime W) v=>markedCappedStateWeight N y (e (.inl 0)) (e (.inl 1)) p v
        (compactExpandedFrequency e z.1.1 z.2.1) (compactExpandedFrequency e z.1.2 z.2.2)) a) =
      if compactCappedAllowed y (e (.inl 0)) (e (.inl 1)) a then
        compactMarkedCoeff e N f A g (assemble a).1 * compactMarkedCoeff e N f A g (assemble a).2 /
        ∏ i, ((Nat.lcm ((assemble a).1 i) ((assemble a).2 i)).totient:ℂ)
      else 0 :=by
  classical
  simp_rw [compact_capped_state_totient]
  split_ifs with ha
  · simp_rw [compact_totient_factorized]
    let F:((Fin k→ℝ)×ℝ)→ℂ:=fun z=>compactTensorDensity k f A z.1*g z.2*
      divisorMellinFactor N (assemble a).1 (compactExpandedFrequency e z.1 z.2)
    let G:((Fin k→ℝ)×ℝ)→ℂ:=fun z=>compactTensorDensity k f A z.1*g z.2*
      divisorMellinFactor N (assemble a).2 (compactExpandedFrequency e z.1 z.2)
    let C:ℂ:=∏ i, ((Nat.lcm ((assemble a).1 i) ((assemble a).2 i)).totient:ℂ)
    have he:(fun z:CompactAugCoord k=>compactAugPairDensity k f A g z *
      (divisorMellinFactor N (assemble a).1 (compactExpandedFrequency e z.1.1 z.2.1)*
       divisorMellinFactor N (assemble a).2 (compactExpandedFrequency e z.1.2 z.2.2)/C)) =
        fun z=> (F (z.1.1,z.2.1)*G (z.1.2,z.2.2))/C :=by
      funext z; unfold F G compactAugPairDensity; ring
    rw [he,integral_div,compact_aug_swap_integral]
    rfl
  · simp
#print axioms compact_totient_factorized
#print axioms compact_aug_swap_integral
#print axioms compact_capped_integrand_factor
end
end Erdos287.CompactPole
