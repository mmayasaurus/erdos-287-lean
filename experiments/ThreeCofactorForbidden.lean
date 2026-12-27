module
public import AnchorPrimeForbidden
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
theorem three_cofactor_forbidden (xs : List Nat) (M p : Nat)
    (h : Counterexample xs) (hmax : ∀ d ∈ xs,d ≤ M) (hp : p.Prime)
    (hb : M<4*p) (hp11 : 11<p) : p∉xs ∧ 2*p∉xs ∧ 3*p∉xs := by
  have hpos : ∀ d ∈ xs,0<d := fun d hd=>by have := h.2.1 d hd;omega
  have ha := absent_of_bounded_multiples p 0 6 3 xs hp.one_lt
    (by intro r hr hr1 hr2; rcases (Nat.dvd_prime hp).mp hr with e|e <;> omega)
    (smallGaps_nodup _ h.2.2.1) hpos h.2.2.2
    (by intro d hd; have := hmax d hd; simp;omega) (by decide) (by change 11<p;exact hp11)
  exact ⟨fun hm=>ha p hm (by simp),fun hm=>ha (2*p) hm (by simp),fun hm=>ha (3*p) hm (by simp)⟩
#print axioms three_cofactor_forbidden
end Erdos287
