import CompactPengActualCappedTail
import Mathlib.Tactic
open MeasureTheory Set Filter
namespace Erdos287.CompactPole
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000

theorem compact_one_divisor_continuous (N:ℝ) (p:ℕ) :
    Continuous (oneDivisorFactor N p) := by
  unfold oneDivisorFactor mellinExponential
  fun_prop

theorem compact_state_numerator_continuous {k:ℕ} (N:ℝ) (p:ℕ) (a:PrimeState k) :
    Continuous (fun z:(Fin k→ℝ)×(Fin k→ℝ)=>stateNumerator N p a z.1 z.2) := by
  have h:=compact_one_divisor_continuous N p
  cases a with
  | absent => exact continuous_const
  | left r => exact h.comp ((continuous_apply r).comp continuous_fst)
  | right r => exact h.comp ((continuous_apply r).comp continuous_snd)
  | both r => exact (h.comp ((continuous_apply r).comp continuous_fst)).mul (h.comp ((continuous_apply r).comp continuous_snd))

theorem compact_prime_state_continuous {k:ℕ} (N:ℝ) (i:Fin k) (p:ℕ) (a:PrimeState k) :
    Continuous (fun z:(Fin k→ℝ)×(Fin k→ℝ)=>primeStateWeight N i p a z.1 z.2) := by
  have h:Continuous (fun z:(Fin k→ℝ)×(Fin k→ℝ)=>stateNumerator N p a z.1 z.2 / ((p:ℂ)-1)):=
    (compact_state_numerator_continuous N p a).div_const _
  cases a with
  | absent => exact continuous_const
  | left r =>
    by_cases hr:stateAllowed i (.left r)
    · simpa only [primeStateWeight,hr,ite_true] using h
    · simp only [primeStateWeight,hr,ite_false];exact continuous_const
  | right r =>
    by_cases hr:stateAllowed i (.right r)
    · simpa only [primeStateWeight,hr,ite_true] using h
    · simp only [primeStateWeight,hr,ite_false];exact continuous_const
  | both r =>
    by_cases hr:stateAllowed i (.both r)
    · simpa only [primeStateWeight,hr,ite_true] using h
    · simp only [primeStateWeight,hr,ite_false];exact continuous_const

theorem compact_marked_capped_state_continuous {k:ℕ} (N:ℝ) (y:ℕ)
    (i j:Fin k) (p:ℕ) (a:PrimeState k) :
    Continuous (fun z:(Fin k→ℝ)×(Fin k→ℝ)=>markedCappedStateWeight N y i j p a z.1 z.2) := by
  by_cases hp:p≤y
  · simpa only [markedCappedStateWeight,hp,ite_true] using compact_prime_state_continuous N i p a
  · by_cases ha:stateAllowed j a
    · simpa only [markedCappedStateWeight,hp,ite_false,twoMarkedStateWeight,ha,ite_true] using compact_prime_state_continuous N i p a
    · simp only [markedCappedStateWeight,hp,ite_false,twoMarkedStateWeight,ha];exact continuous_const

/-- Measurability follows from the finite-support expansion, not from
assuming uniform convergence of the entire Euler product. -/
theorem compact_capped_euler_measurable {k W:ℕ} {N:ℝ} (hN:1<N)
    (y:ℕ) (i j:Fin k) :
    Measurable (fun z:(Fin k→ℝ)×(Fin k→ℝ)=>
      ∏' p:OutsidePrime W,∑ a:PrimeState k,markedCappedStateWeight N y i j p a z.1 z.2) := by
  have hprod:∀ z:(Fin k→ℝ)×(Fin k→ℝ),
      (∏' p:OutsidePrime W,∑ a:PrimeState k,markedCappedStateWeight N y i j p a z.1 z.2)=
        ∑' d:PrimeDecoration k W, decorationProduct (fun (p:OutsidePrime W) v=>markedCappedStateWeight N y i j p v z.1 z.2) d:=by
    intro z
    exact (hasProd_state_sums (fun (p:OutsidePrime W) v=>markedCappedStateWeight N y i j p v z.1 z.2) (fun p=>markedCappedStateWeight_zero N y i j p z.1 z.2)
      (markedCapped_products_summable hN y i j z.1 z.2)).tprod_eq
  simp_rw [hprod]
  letI : Countable (PrimeDecoration k W) := Function.Injective.countable assemble_injective
  apply Measurable.tsum
  intro d
  unfold decorationProduct
  exact (continuous_finsetProd _ fun (p:OutsidePrime W) _=>compact_marked_capped_state_continuous N y i j p (d p)).measurable

#print axioms compact_capped_euler_measurable
end
end Erdos287.CompactPole
