module
public import W203
public import PowerOneHit
public import OMAExtendedInterval
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

theorem w204Window : intervalExcluded (oneHitN+1) oneHitU := by
  intro xs M hx hm hmax hlo hhi
  rcases hx with ⟨_, hpos', hg, he⟩
  have hn := smallGaps_nodup xs hg
  have hpos : ∀ d ∈ xs, 0 < d := fun d hd => by have := hpos' d hd; omega
  have hmax' : ∀ d ∈ xs, d ≤ oneHitU := fun d hd => Nat.le_trans (hmax d hd) hhi
  have pp : ∀ r, r ∣ oneHitP → 1 < r → r < oneHitP → False := by
    intro r hr h1 h2
    rcases (Nat.dvd_prime oneHitP_prime).mp hr with h|h <;> omega
  have pq : ∀ r, r ∣ oneHitQ → 1 < r → r < oneHitQ → False := by
    intro r hr h1 h2
    rcases (Nat.dvd_prime oneHitQ_prime).mp hr with h|h <;> omega
  have hp' := absent_of_bounded_multiples oneHitP 574 (listLCM (List.range' 1 10)) 10
    xs oneHitP_prime.one_lt pp hn hpos he
    (fun d hd=> (hmax' d hd).trans_lt (by decide +kernel)) (lcm_cofactors 10) (by decide +kernel)
  have hq' := absent_of_bounded_multiples oneHitQ 0 (listLCM (List.range' 1 2)) 2
    xs oneHitQ_prime.one_lt pq hn hpos he
    (fun d hd=> (hmax' d hd).trans_lt (by decide +kernel)) (lcm_cofactors 2) (by decide +kernel)
  have h0 : oneHitN ∉ xs := fun hd=>hp' _ hd (by decide +kernel)
  have h1 : oneHitN+1 ∉ xs := fun hd=>hq' _ hd (by decide +kernel)
  obtain ⟨d,hd,hnd⟩ := harmonic_low_member_oma_tight oneHitN oneHitU xs hn
    (by decide +kernel) (by rfl) hmax' hpos he
  have hleft : d < oneHitN := Nat.lt_of_le_of_ne hnd (fun hh=>h0 (hh ▸ hd))
  have hright : oneHitN+1 < M := Nat.lt_of_le_of_ne hlo (fun hh=>h1 (hh.symm ▸ hm))
  exact no_internal_two_omissions xs oneHitN hg ⟨d,hd,hleft⟩ ⟨M,hm,hright⟩ h0 h1

theorem w204Complete : intervalExcluded 2 oneHitU :=
  intervalExcluded_join _ _ _ _ w203Complete w204Window (by decide +kernel)
theorem gap_at_least_three_w204 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ oneHitU) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w204Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w204Window
#print axioms gap_at_least_three_w204
end Erdos287
