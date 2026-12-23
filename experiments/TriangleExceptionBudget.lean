module
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section
namespace Erdos287
open Finset

/-- Every triangle whose edges must touch a bad label contains at
least two bad labels. -/
theorem triangle_bad_budget (E : Finset ℕ) (p q r : ℕ)
    (hpq : p≠q) (hpr : p≠r) (hqr : q≠r)
    (h₁ : p∈E ∨ q∈E) (h₂ : q∈E ∨ r∈E)
    (h₃ : r∈E ∨ p∈E) :
    2≤(({p,q,r}:Finset ℕ).filter (·∈E)).card := by
  classical
  by_cases hp : p∈E <;> by_cases hq : q∈E <;> by_cases hr : r∈E <;>
    simp_all [Finset.filter_insert, Finset.filter_singleton]

/-- For disjoint blocks, local exception costs add. A block can be an
edge, triangle, or a larger subgraph with a certified vertex-cover cost. -/
theorem disjoint_block_exception_budget (C : Finset ℕ) (V : ℕ→Finset ℕ)
    (E : Finset ℕ) (cost : ℕ→ℕ)
    (hdis : ∀ i∈C,∀ j∈C,i≠j → Disjoint (V i) (V j))
    (hcost : ∀ i∈C,cost i≤((V i).filter (·∈E)).card) :
    ∑ i∈C,cost i ≤ E.card := by
  classical
  let F := fun i => (V i).filter (·∈E)
  have hdis' : ∀ i∈C,∀ j∈C,i≠j → Disjoint (F i) (F j) := by
    intro i hi j hj hne
    exact (hdis i hi j hj hne).mono (filter_subset _ _) (filter_subset _ _)
  have hsub : C.biUnion F ⊆ E := by
    intro p hp
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp hp).2
  calc
    _ ≤ ∑ i∈C,(F i).card := sum_le_sum hcost
    _ = (C.biUnion F).card := by
      rw [card_biUnion]
      exact hdis'
    _ ≤ E.card := card_le_card hsub

#print axioms triangle_bad_budget
#print axioms disjoint_block_exception_budget
end Erdos287
