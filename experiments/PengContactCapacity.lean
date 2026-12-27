import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- If each marked carrier can cover at most two contact edges,
the total number of edges is at most twice the occupancy budget.
This formalizes the weaker necessary condition from bounded positive
row occupancy; independent configurations satisfy it automatically. -/
theorem bounded_contact_edge_cover {E V : Type*} [DecidableEq E] [DecidableEq V]
    (edges:Finset E) (sites:Finset V) (cover:E→V) (r:ℕ)
    (hcover:∀ e∈edges,cover e∈sites)
    (hcap:∀ v∈sites,(edges.filter (fun e=>cover e=v)).card≤2)
    (hbudget:sites.card≤r) : edges.card≤2*r := by
  have he:∑ v∈sites,(edges.filter (fun e=>cover e=v)).card=edges.card:=by
    classical
    rw [←Finset.card_biUnion]
    · congr 1
      ext e
      simp only [Finset.mem_biUnion,Finset.mem_filter]
      constructor
      · rintro ⟨v,hv,he,_⟩;exact he
      · intro he;exact ⟨cover e,hcover e he,he,rfl⟩
    · intro a ha b hb hab
      apply Finset.disjoint_left.mpr
      intro e hea heb
      exact hab ((Finset.mem_filter.mp hea).2.symm.trans (Finset.mem_filter.mp heb).2)
  have hh:=Finset.sum_le_sum hcap
  rw [he] at hh
  simp at hh
  omega

#print axioms bounded_contact_edge_cover
end Erdos287
