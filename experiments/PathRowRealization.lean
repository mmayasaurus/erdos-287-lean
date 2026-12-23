module
public import PathConflictCompression
public import RowCompatibility
@[expose] public section
namespace Erdos287
/-- Local states are independent witnesses for disjoint rows. In this
abstract form the two endpoint clause is not merely necessary: one
can realize all internal requests using actual row states. -/
theorem path_realization {State : Nat→Type} (n : Nat)
    (L R : (i : Nat) → State i → Bool)
    (A B : Bool)
    (hleft : ∀ i, i≤n → ∃ s, L i s=true)
    (hright : ∀ i, i≤n → ∃ s, R i s=true)
    (hconflict : ∀ i, i≤n → ∀ s, ¬(L i s=true ∧ R i s=true)) :
    (∃ S : (i : Fin (n+1)) → State i.val,
      (A=true ∨ L 0 (S ⟨0,by omega⟩)=true) ∧
      (B=true ∨ R n (S ⟨n,by omega⟩)=true) ∧
      (∀ i : Nat, ∀ hi : i<n,
        R i (S ⟨i,by omega⟩)=true ∨ L (i+1) (S ⟨i+1,by omega⟩)=true))
      ↔ A=true ∨ B=true := by
  constructor
  · rintro ⟨S,hA,hB,hE⟩
    let l : Nat→Bool := fun i => if h : i≤n then L i (S ⟨i,by omega⟩) else false
    let r : Nat→Bool := fun i => if h : i≤n then R i (S ⟨i,by omega⟩) else false
    apply (path_contact_equiv n A B).mp
    refine ⟨l,r,?_,?_,?_,?_⟩
    · simpa [l] using hA
    · simpa [r] using hB
    · intro i hi; simpa [l,r,hi] using hconflict i hi (S ⟨i,by omega⟩)
    · intro i hi; simpa [l,r,show i≤n by omega,show i+1≤n by omega] using hE i hi
  · intro h
    rcases h with ha|hb
    · let S : (i : Fin (n+1)) → State i.val := fun i => Classical.choose (hright i.val (by omega))
      have hs : ∀ i : Fin (n+1), R i.val (S i)=true := fun i=>Classical.choose_spec (hright i.val (by omega))
      exact ⟨S,Or.inl ha,Or.inr (hs ⟨n,by omega⟩),fun i hi=>Or.inl (hs ⟨i,by omega⟩)⟩
    · let S : (i : Fin (n+1)) → State i.val := fun i => Classical.choose (hleft i.val (by omega))
      have hs : ∀ i : Fin (n+1), L i.val (S i)=true := fun i=>Classical.choose_spec (hleft i.val (by omega))
      exact ⟨S,Or.inr (hs ⟨0,by omega⟩),Or.inl hb,fun i hi=>Or.inr (hs ⟨i+1,by omega⟩)⟩
#print axioms path_realization
end Erdos287
