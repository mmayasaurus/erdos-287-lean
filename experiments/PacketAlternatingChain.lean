module
public import PacketCardSaturation
@[expose] public section
namespace Erdos287
/-- A saturated chain of paired edges propagates a single absent
site through any number of alternating choices. -/
theorem saturated_alternating_chain (X : Nat→Prop) (a k : Nat)
    (hgap : ∀ n, a≤n → n+1≤a+2*k → X n ∨ X (n+1))
    (hpair : ∀ i<k,X (a+2*i) → ¬X (a+2*i+1))
    (h0 : ¬ X (a+2*k)) :
    ∀ j≤k, ¬ X (a+2*j) := by
  have hrec : ∀ i≤k, ¬X (a+2*(k-i)) := by
    intro i
    induction i with
    | zero => intro hi; simpa using h0
    | succ i ih =>
      intro hi
      have hk : i≤k := by omega
      have h := ih hk
      let j := k-(i+1)
      have hj : j<k := by dsimp [j];omega
      have hnext : a+2*(k-i)=a+2*j+2 := by dsimp [j];omega
      rw [hnext] at h
      have hsel := (hgap (a+2*j+1) (by omega) (by omega)).resolve_right h
      intro hs
      exact hpair j hj hs hsel
  intro j hj
  have h := hrec (k-j) (by omega)
  have he : k-(k-j)=j := by omega
  rwa [he] at h
#print axioms saturated_alternating_chain
end Erdos287

namespace Erdos287
theorem saturated_chain_conflict (X : Nat→Prop) (a k : Nat)
    (hgap : ∀ n, a≤n → n+1≤a+2*k → X n ∨ X (n+1))
    (hpair : ∀ i<k,X (a+2*i) → ¬X (a+2*i+1))
    (hstart : X a) (hend : ¬X (a+2*k)) : False := by
  have h := saturated_alternating_chain X a k hgap hpair hend 0 (by omega)
  exact h (by simpa using hstart)
#print axioms saturated_chain_conflict
end Erdos287
