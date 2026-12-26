import SinkPathMixedActual
import CyclicBlockMixed
import ActualOrdinaryPeeling
open scoped BigOperators
namespace Erdos287

/-- Reachability inside a remaining set implies ordinary reachability. -/
theorem remaining_reachable_to_base {I:Type*} (V:Finset I) (edge:I→I→Prop)
    {u v:I} (h:Relation.ReflTransGen (remainingEdge V edge) u v) :
    Relation.ReflTransGen edge u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail h he ih => exact ih.tail he.2.2

/-- All non-singleton strongly connected steps lie in the designated
    mixed core. Pure singleton steps are bounded independently. -/
theorem sink_step_card_budget {I:Type*} [DecidableEq I]
    (A B E:Finset ℕ) (label:ℕ→I) (V S:Finset I) (Q M:ℕ)
    (hE:Q*E.card≤M)
    (hmix:∀ i, (∃ n∈A\B,label n=i)→(∃ n∈B\A,label n=i)→
      mixedBlockSites A B label {i}⊆E)
    (hsingle:∀ i∈V,Q*(mixedBlockSites A B label {i}).card≤M)
    (hS:S⊆V) (hne:S.Nonempty)
    (hreach:∀ i∈S,∀ j∈S,Relation.ReflTransGen (remainingEdge V (blockEdge A B label)) i j) :
    Q*(mixedBlockSites A B label S).card≤M := by
  classical
  by_cases hcard:S.card≤1
  · obtain ⟨i,hi⟩ := hne
    have hEq : S={i} := Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hi) (by simpa using hcard) |>.symm
    rw [hEq]
    exact hsingle i (hS hi)
  · have hsub : mixedBlockSites A B label S⊆E := by
      intro n hn
      obtain ⟨hnAB,hnS⟩ := Finset.mem_filter.mp hn
      have hex : ∃ j∈S,label n≠j := by
        by_contra! hh
        have hs : S⊆{label n} := fun j hj=>Finset.mem_singleton.mpr (hh j hj).symm
        have hc := Finset.card_le_card hs
        simp at hc
        omega
      obtain ⟨j,hj,hne'⟩ := hex
      obtain ⟨ha,hb⟩ := reachable_mixed_block A B label hne'
        (remaining_reachable_to_base V _ (hreach _ hnS j hj))
        (remaining_reachable_to_base V _ (hreach j hj _ hnS))
      exact hmix _ ha hb (Finset.mem_filter.mpr ⟨hnAB,Finset.mem_singleton_self _⟩)
    exact (Nat.mul_le_mul_left _ (Finset.card_le_card hsub)).trans hE

/-- Every block step in a certified sink path lies within the common
    site budget under the mixed-core and singleton hypotheses. -/
theorem sink_path_step_budget {I:Type*} [DecidableEq I]
    (A B E:Finset ℕ) (label:ℕ→I) (U C:Finset I) (L:List (Finset I)) (Q M:ℕ)
    (hE:Q*E.card≤M)
    (hmix:∀ i, (∃ n∈A\B,label n=i)→(∃ n∈B\A,label n=i)→
      mixedBlockSites A B label {i}⊆E)
    (hsingle:∀ i∈U,Q*(mixedBlockSites A B label {i}).card≤M)
    (hpath:SinkPath U (blockEdge A B label) C L) :
    ∀ S∈L,Q*(mixedBlockSites A B label S).card≤M := by
  induction hpath with
  | done => simp
  | @step C S tail hS hn hclosed hreach htail ih =>
    intro T hT
    rcases List.mem_cons.mp hT with rfl|hT
    · exact sink_step_card_budget A B E label (U\C) T Q M hE hmix
        (fun i hi=>hsingle i (Finset.mem_sdiff.mp hi).1) hS hn hreach
    · exact ih T hT
#print axioms remaining_reachable_to_base
#print axioms sink_step_card_budget
#print axioms sink_path_step_budget
end Erdos287
