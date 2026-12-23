module
public import CofactorCount
@[expose] public section
namespace Erdos287

/-- An exact finite version of the obstacle behind global density claims:
    two equal-sized sets of hits can be supported on opposite halves. -/
theorem matched_edges_no_forcing (m : Nat) :
    ∃ (S : Finset (Nat×Bool)), S.card=m ∧
      (∀ i : Nat, ¬ ((i,true)∈S ∧ (i,false)∈S)) := by
  let emb : Nat ↪ Nat×Bool := ⟨fun i => (i,true),fun x y h=>congrArg Prod.fst h⟩
  refine ⟨(Finset.range m).map emb,by simp,?_⟩
  intro i h
  obtain ⟨j,hj,he⟩ := Finset.mem_map.mp h.2
  change (j,true)=(i,false) at he
  cases he

#print axioms matched_edges_no_forcing
end Erdos287
