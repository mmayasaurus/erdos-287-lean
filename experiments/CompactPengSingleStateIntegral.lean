import CompactPengSingleEuler
import CompactPengCappedStateCoeff
import CompactPengDecorationMarkedEquiv
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter Erdos287.ZeroMomentMellin Erdos287.EulerFactors
set_option maxHeartbeats 1500000
local instance (p:Prop):Decidable p:=Classical.propDecidable p
theorem compact_single_allowed_iff {k W:ℕ} (i:Fin k) (a:PrimeDecoration k W):
    compactCappedAllowed 0 i i a↔compactTupleAllowed W (assemble a) ∧ (assemble a).1 i=1 ∧ (assemble a).2 i=1:=by
  constructor
  · intro h
    exact ⟨compact_assemble_allowed a,compact_capped_mark_one 0 i i a h⟩
  · intro h
    apply (compact_capped_allowed_iff 0 i i a).mpr
    refine ⟨h.1, h.2,?_⟩
    intro p hp hd
    rw [h.2.1,h.2.2] at hd
    exact False.elim (hd.elim hp.not_dvd_one hp.not_dvd_one)
theorem compact_single_state_factorized {k W:ℕ} (N:ℝ) (i:Fin k) (a:PrimeDecoration k W) (s t:Fin k→ℝ):
    decorationProduct (fun (p:OutsidePrime W) v=>primeStateWeight N i p v s t) a =
      if (assemble a).1 i=1 ∧ (assemble a).2 i=1 then
      divisorMellinFactor N (assemble a).1 s*divisorMellinFactor N (assemble a).2 t/
        ∏ j,((Nat.lcm ((assemble a).1 j) ((assemble a).2 j)).totient:ℂ)
      else 0:=by
  have h:=compact_capped_state_totient N 0 i i a s t
  simp_rw [compact_same_mark_state,compact_single_allowed_iff,compact_assemble_allowed,true_and,compact_totient_factorized] at h
  exact h
theorem compact_single_state_integral {k U D:ℕ} {N:ℝ} (hN:1<N)
    (i:Fin k) (F:((Fin k→ℝ)×(Fin k→ℝ))→ℂ) (hF:Integrable F):
    (∫ z,F z*compactSingleEuler (U:=U) (D:=D) N i z.1 z.2)=
      ∑' a:PrimeDecoration k (preSieveModulus U D),∫ z:((Fin k→ℝ)×(Fin k→ℝ)),F z*
        decorationProduct (fun (p:OutsidePrime (preSieveModulus U D)) v=>primeStateWeight N i p v z.1 z.2) a:=by
  let W:=preSieveModulus U D
  let w:PrimeDecoration k W→((Fin k→ℝ)×(Fin k→ℝ))→ℂ:=fun a z=>
    decorationProduct (fun (p:OutsidePrime W) v=>primeStateWeight N i p v z.1 z.2) a
  let C:PrimeDecoration k W→ℝ:=fun a=>tupleTotientMajorant k (Real.log N)⁻¹ (assemble a)
  have hw (a:PrimeDecoration k W):AEStronglyMeasurable (w a) volume:=by
    unfold w decorationProduct
    exact (continuous_finsetProd _ fun (p:OutsidePrime W) _=>compact_prime_state_continuous N i p (a p)).aestronglyMeasurable
  have hC:Summable C:=(tupleTotientMajorant_summable k (inv_pos.mpr (Real.log_pos hN))).comp_injective assemble_injective
  have h0(a:PrimeDecoration k W):0≤C a:=tupleTotientMajorant_nonneg _ _ _
  have hB(a:PrimeDecoration k W):∀ᵐ z ∂volume,‖w a z‖≤C a:=Eventually.of_forall fun z=>by
    simp only [w,←compact_same_mark_state N 0 i]
    exact (markedCapped_products_norm_le N 0 i i a z.1 z.2).trans (totientStateWeight_products_norm_le hN a z.1 z.2)
  letI : Countable (PrimeDecoration k W):=Function.Injective.countable assemble_injective
  have hprod(z:(Fin k→ℝ)×(Fin k→ℝ)):compactSingleEuler (U:=U) (D:=D) N i z.1 z.2=∑' a,w a z:=by
    unfold compactSingleEuler w
    simp only [←compact_same_mark_factor N 0 i,←compact_same_mark_state N 0 i,←markedCappedStateWeight_sum]
    exact (hasProd_state_sums (fun (p:OutsidePrime W) v=>markedCappedStateWeight N 0 i i p v z.1 z.2) (fun p=>markedCappedStateWeight_zero N 0 i i p z.1 z.2) (markedCapped_products_summable hN 0 i i z.1 z.2)).tprod_eq
  simp_rw [hprod]
  exact compact_decoration_fubini volume F hF w hw C hC h0 hB
#print axioms compact_single_allowed_iff
#print axioms compact_single_state_factorized
#print axioms compact_single_state_integral
end
end Erdos287.CompactPole
