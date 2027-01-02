import CompactPengActualStateExpansion
import CompactPengPrimitiveSupport
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p
/-- Separate the discrete admissibility predicate from the oscillatory
part of each prime decoration. -/
def compactCappedAllowed {k W:ℕ} (y:ℕ) (i j:Fin k) (a:PrimeDecoration k W):Prop:=
  ∀ p∈a.support,stateAllowed i (a p) ∧ ((p:ℕ)≤y ∨ stateAllowed j (a p))

theorem compact_capped_state_totient {k W:ℕ} (N:ℝ) (y:ℕ) (i j:Fin k)
    (a:PrimeDecoration k W) (s t:Fin k→ℝ) :
    decorationProduct (fun (p:OutsidePrime W) v=>markedCappedStateWeight N y i j p v s t) a=
       if compactCappedAllowed y i j a then decorationProduct (fun (p:OutsidePrime W) v=>totientStateWeight N p v s t) a else 0 :=by
  classical
  unfold compactCappedAllowed
  by_cases h:∀ p∈a.support,stateAllowed i (a p) ∧ ((p:ℕ)≤y ∨ stateAllowed j (a p))
  · rw [if_pos h]
    unfold decorationProduct
    apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨hi,hj⟩:=h p hp
    have hz:a p≠0:=Finsupp.mem_support_iff.mp hp
    by_cases hpy:(p:ℕ)≤y
    · unfold markedCappedStateWeight;dsimp only;rw [if_pos hpy]
      cases hv:a p <;> simp_all [primeStateWeight,totientStateWeight,stateAllowed]
    · have hj':stateAllowed j (a p):=hj.resolve_left hpy
      unfold markedCappedStateWeight twoMarkedStateWeight
      dsimp only
      rw [if_neg hpy,if_pos hj']
      cases hv:a p <;> simp_all [primeStateWeight,totientStateWeight,stateAllowed]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨p,hp,hpbad⟩:=h
    unfold decorationProduct
    apply Finset.prod_eq_zero hp
    by_cases hpy:(p:ℕ)≤y
    · have hi:¬stateAllowed i (a p):=fun hi=>not_lt_of_ge hpy (hpbad hi).1
      unfold markedCappedStateWeight
      dsimp only
      rw [if_pos hpy]
      cases hv:a p <;> simp_all [primeStateWeight,stateAllowed]
    · unfold markedCappedStateWeight
      dsimp only
      rw [if_neg hpy]
      by_cases hj:stateAllowed j (a p)
      · have hi:¬stateAllowed i (a p):=fun hi=>(hpbad hi).2 hj
        unfold twoMarkedStateWeight
        rw [if_pos hj]
        cases hv:a p <;> simp_all [primeStateWeight,stateAllowed]
      · simp [twoMarkedStateWeight,hj]
#print axioms compact_capped_state_totient
end
end Erdos287.CompactPole
