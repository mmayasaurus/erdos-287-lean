import TopPrimePairWindow
open scoped BigOperators
namespace Erdos287
/-- Ordinary prime distribution in two progressions can force selected
denominators of both parities divisible by a common arbitrary modulus.
This is the finite input for the BV argument, not the analytic estimate. -/
theorem parity_prime_anchors (xs : List ℕ) (M : ℕ) (P Q : Finset ℕ) (r : ℕ)
    (hx : Counterexample xs) (hmax : ∀ d∈xs,d≤M)
    (hP : ∀ p∈P,p.Prime ∧ 7<p ∧ M<3*p ∧ p<M ∧ r∣p-1)
    (hQ : ∀ q∈Q,q.Prime ∧ 7<q ∧ M<3*q ∧ 2*q<M ∧ r∣2*q-1)
    (hloP : ∀ p∈P,∃ a∈xs,a < p-1) (hloQ : ∀ q∈Q,∃ a∈xs,a < 2*q-1)
    (hM : M∈xs) :
    P.card≤(xs.toFinset.filter (fun n=>n%2=0 ∧ r∣n)).card ∧
    Q.card≤(xs.toFinset.filter (fun n=>n%2=1 ∧ r∣n)).card := by
  classical
  have hgp := hx.2.2.1
  have h1 : P.image (fun p=>p-1)⊆xs.toFinset.filter (fun n=>n%2=0 ∧ r∣n) := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hpp,hp7,hpM,hpM',hr⟩ := hP p hp
    have hno := (prime_or_double_forbidden xs M p hx hmax hpp hpM (by omega)).1
    obtain ⟨a,ha,hal⟩ := hloP p hp
    have hhit := gap_two_internal_hit xs (p-1) hgp ⟨a,ha,by omega⟩ ⟨M,hM,by omega⟩
    have hmem : p-1∈xs := hhit.resolve_right (by simpa [show p-1+1=p by omega] using hno)
    have hodd := Nat.odd_iff.mp (hpp.odd_of_ne_two (by omega))
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hmem,by omega,hr⟩
  have h2 : Q.image (fun q=>2*q-1)⊆xs.toFinset.filter (fun n=>n%2=1 ∧ r∣n) := by
    intro n hn
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hqp,hq7,hqM,hqM',hr⟩ := hQ q hq
    have hno := (prime_or_double_forbidden xs M q hx hmax hqp hqM (by omega)).2
    obtain ⟨a,ha,hal⟩ := hloQ q hq
    have hhit := gap_two_internal_hit xs (2*q-1) hgp ⟨a,ha,by omega⟩ ⟨M,hM,by omega⟩
    have hmem : 2*q-1∈xs := hhit.resolve_right (by simpa [show 2*q-1+1=2*q by omega] using hno)
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hmem,by omega,hr⟩
  have hc1 := Finset.card_le_card h1
  have hc2 := Finset.card_le_card h2
  rw [Finset.card_image_of_injOn (fun p hp q hq he=>by
    have hp' := (hP p hp).2.1
    have hq' := (hP q hq).2.1
    change p-1=q-1 at he;omega)] at hc1
  rw [Finset.card_image_of_injOn (fun p hp q hq he=>by
    have hp' := (hQ p hp).2.1
    have hq' := (hQ q hq).2.1
    change 2*p-1=2*q-1 at he;omega)] at hc2
  exact ⟨hc1,hc2⟩
#print axioms parity_prime_anchors
end Erdos287
