module
public import ExceptionCounting
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section
namespace Erdos287
open scoped BigOperators
/-- An exceptional prime can spoil at most K cofactor sites. The
    bound on exceptional primes therefore lifts to exceptional sites. -/
theorem bad_site_count_bound (cs ps : Finset Nat) (w : Nat→Nat) (T K : Nat)
    (hnums : ∀ s⊆cs, s.Nonempty → 0 < ∑ j∈s, w j ∧ (∑ j∈s, w j)<T*T)
    (hbad : ∀ p∈ps, p.Prime ∧ T≤p ∧
        ∃ s∈cs.powerset, s.Nonempty ∧ p∣(∑ j∈s, w j)) :
    (ps.biUnion (fun p => (Finset.Icc 1 K).image (fun k => k*p))).card
      ≤ K*2^cs.card := by
  have h := bad_prime_count_bound cs ps w T hnums hbad
  have hcard : ∀ p∈ps, ((Finset.Icc 1 K).image (fun k => k*p)).card≤K := by
    intro p hp
    have hh := Finset.card_image_le (s:=Finset.Icc 1 K) (f:=fun k=>k*p)
    simpa using hh
  have hsum : (∑ p∈ps, ((Finset.Icc 1 K).image (fun k => k*p)).card)≤ps.card*K := by
    have hh : (∑ p∈ps, ((Finset.Icc 1 K).image (fun k => k*p)).card)≤∑ _p∈ps,K :=
      Finset.sum_le_sum hcard
    simpa using hh
  calc
   _ ≤ ∑ p∈ps, ((Finset.Icc 1 K).image (fun k=>k*p)).card := Finset.card_biUnion_le
   _ ≤ ps.card*K := hsum
   _ ≤ K*2^cs.card := by rw [Nat.mul_comm K]; exact Nat.mul_le_mul_right _ h

/-- Removing an exceptional site destroys at most two candidate ordered
    adjacent pairs. Any larger count leaves a hit not spoiled by this set. -/
theorem pairs_survive_small_exception_set (S E : Finset Nat)
    (h : 2*E.card < S.card) : ∃ d∈S, d∉E ∧ d+1∉E := by
  classical
  by_contra hn
  have hh : ∀ d∈S, d∈E ∨ d+1∈E := by
    intro d hd
    by_contra hc
    apply hn
    exact ⟨d,hd,by tauto,by tauto⟩
  have hsub : S ⊆ E ∪ E.image (·-1) := by
    intro d hd
    rcases hh d hd with he|he
    · exact Finset.mem_union_left _ he
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨d+1,he,by omega⟩
  have hcard := Finset.card_le_card hsub
  have hu := Finset.card_union_le (s:=E) (t:=E.image (·-1))
  have hi := Finset.card_image_le (s:=E) (f:=(·-1))
  omega

#print axioms bad_site_count_bound
#print axioms pairs_survive_small_exception_set
end Erdos287
