import CompactPengCappedStateFubini
import CompactPengZeroLowFrequency
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter Erdos287.ZeroMomentMellin Erdos287.EulerFactors Erdos287.BFMCoefficients
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

theorem compact_zero_state_factorized {k W:ℕ} (N:ℝ) (a:PrimeDecoration k W) (s t:Fin k→ℝ):
    decorationProduct (fun (p:OutsidePrime W) v=>stateWeight N p v s t) a =
      divisorMellinFactor N (assemble a).1 s * divisorMellinFactor N (assemble a).2 t /
        ∏ i, (Nat.lcm ((assemble a).1 i) ((assemble a).2 i):ℂ):=by
  have hstate:∀ p∈a.support,stateWeight N p (a p) s t=stateNumerator N p (a p) s t/(p:ℂ):=by
    intro p hp
    have hn:a p≠.absent:=Finsupp.mem_support_iff.mp hp
    cases h:a p <;> simp_all [stateWeight]
  unfold decorationProduct
  rw [Finset.prod_congr rfl hstate,Finset.prod_div_distrib,divisorMellinFactor_assemble_product]
  congr 1
  exact_mod_cast (assemble_modulus_product a).symm

theorem compact_zero_state_norm_le_totient {k W:ℕ} (N:ℝ) (a:PrimeDecoration k W) (s t:Fin k→ℝ):
    ‖decorationProduct (fun (p:OutsidePrime W) v=>stateWeight N p v s t) a‖≤
      ‖decorationProduct (fun (p:OutsidePrime W) v=>totientStateWeight N p v s t) a‖:=by
  unfold decorationProduct
  rw [norm_prod,norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _)
  intro p hp
  have hpn: (2:ℝ)≤p.val:=by exact_mod_cast p.property.1.two_le
  have hne:a p≠.absent:=Finsupp.mem_support_iff.mp hp
  cases h:a p <;> simp_all only [stateWeight,totientStateWeight,norm_div,Complex.norm_natCast,ne_eq,not_true_eq_false]
  all_goals
    rw [←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith:0≤(p.val:ℝ)-1)]
    apply div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) (by linarith)

theorem compact_zero_state_summable {k W:ℕ} {N:ℝ} (hN:1<N) (s t:Fin k→ℝ):
    Summable (fun a:PrimeDecoration k W=>decorationProduct (fun (p:OutsidePrime W) v=>stateWeight N p v s t) a):=by
  apply Summable.of_norm
  exact ((tupleTotientMajorant_summable k (inv_pos.mpr (Real.log_pos hN))).comp_injective assemble_injective).of_nonneg_of_le
    (fun _=>norm_nonneg _) (fun a=>(compact_zero_state_norm_le_totient N a s t).trans (totientStateWeight_products_norm_le hN a s t))

theorem compact_zero_state_sum {k:ℕ} {p:ℕ} (hp:p.Prime) (N:ℝ) (s t:Fin k→ℝ):
    (∑ a:PrimeState k,stateWeight N p a s t)=
      primeLocalFactor p (p:ℝ) (fun i=>mellinShift N (s i)) (fun i=>mellinShift N (t i)):=by
  rw [←(primeStateEquiv k).symm.sum_comp]
  simp only [Fintype.sum_option,Fintype.sum_sum_type,primeStateEquiv,Equiv.symm_mk,Equiv.coe_fn_mk]
  change 1+(_+(_+_))=_
  simp_rw [←Finset.sum_add_distrib]
  have h:∀ i:Fin k,stateWeight N p (.left i) s t+(stateWeight N p (.right i) s t+stateWeight N p (.both i) s t)=coordinatePrimeContribution N p (s i) (t i):=fun i=>by simpa only [add_assoc] using stateWeight_coordinate_sum hp N s t i
  simp_rw [h,coordinatePrimeContribution_eq hp]
  unfold primeLocalFactor localFactor primePower
  push_cast
  rw [Finset.mul_sum]
  simp only [neg_div,Finset.sum_neg_distrib,←sub_eq_add_neg]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring
#print axioms compact_zero_state_factorized
#print axioms compact_zero_state_summable
#print axioms compact_zero_state_sum
end
end Erdos287.CompactPole
