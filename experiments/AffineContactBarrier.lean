import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- In a set of potential arithmetic contact vertices, split by parity.
    At least one part contains at least half of all vertices. -/
theorem parity_independent_majority {V : Type*} [DecidableEq V]
    (S : Finset V) (d : V→ℕ) :
    ∃ T⊆S, S.card≤2*T.card ∧
      ∀ i∈T,∀ j∈T, d i+1≠d j := by
  classical
  let A := S.filter (fun i=>d i%2=0)
  let B := S.filter (fun i=>d i%2≠0)
  have hsplit : A.card+B.card=S.card := S.card_filter_add_card_filter_not (fun i=>d i%2=0)
  by_cases h:A.card≤B.card
  · refine ⟨B,Finset.filter_subset _ _,by omega,?_⟩
    intro i hi j hj he
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    omega
  · refine ⟨A,Finset.filter_subset _ _,by omega,?_⟩
    intro i hi j hj he
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    omega

/-- Affine scaled denominator identities cannot yield contacts
    between forms with different slopes: check two parameter values. -/
theorem affine_contact_same_slope (a b c d : ℕ)
    (h0 : b+1=d) (h1 : a+b+1=c+d) :
    a=c := by omega

/-- The contact graph of affine denominator identities always has a
    contact-free set of at least half its vertices, even if slope
    classes overlap. A logarithmic prime-count guarantee on its own
    cannot force one of the desired contacts. -/
theorem affine_scaled_contact_barrier {V : Type*} [DecidableEq V]
    (S : Finset V) (a b c : V→ℕ) :
    ∃ T⊆S, S.card≤2*T.card ∧
      ∀ i∈T,∀ j∈T, ¬∀ t:ℕ,c i*(a i*t+b i)+1=c j*(a j*t+b j) := by
  obtain ⟨T,hT,hsize,hi⟩ := parity_independent_majority S (fun i=>c i*b i)
  refine ⟨T,hT,hsize,?_⟩
  intro i hi' j hj h
  exact hi i hi' j hj (by simpa using h 0)

#print axioms parity_independent_majority
#print axioms affine_contact_same_slope
#print axioms affine_scaled_contact_barrier
end Erdos287
