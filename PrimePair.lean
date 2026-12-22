module

public import BridgeCore

@[expose] public section

namespace Erdos287

/-- A general adjacent pair of excluded prime multiples certifies an entire window. -/
theorem interval_adjacent_prime_multiples
    (p q n U A B k l : Nat)
    (pp : 1 < p) (pq : 1 < q)
    (primeP : ∀ r, r ∣ p → 1 < r → r < p → False)
    (primeQ : ∀ r, r ∣ q → 1 < r → r < q → False)
    (hpn : p ∣ n) (hqn : q ∣ n+1)
    (hk : U < (k+1)*p) (hl : U < (l+1)*q)
    (ha : ∀ c ∈ List.range' 1 k, c ∣ A ∧ 0 < A/c)
    (hb : ∀ c ∈ List.range' 1 l, c ∣ B ∧ 0 < B/c)
    (ha' : ((List.range' 1 k).map (fun c => A/c)).sum < p)
    (hb' : ((List.range' 1 l).map (fun c => B/c)).sum < q)
    (hblock : 0 < n/64) (hu : U ≤ 173*(n/64)) :
    intervalExcluded (n+1) U := by
  intro xs M hx hm hmax hlo hhi
  rcases hx with ⟨_, hpos', hg, he⟩
  have hn := smallGaps_nodup xs hg
  have hpos : ∀ d ∈ xs, 0 < d := fun d hd => by have := hpos' d hd; omega
  have hmax' : ∀ d ∈ xs, d ≤ U := fun d hd => Nat.le_trans (hmax d hd) hhi
  have hp' := absent_of_bounded_multiples p 0 A k xs pp primeP hn hpos he
    (by simpa using fun d dj => Nat.lt_of_le_of_lt (hmax' d dj) hk) ha ha'
  have hq' := absent_of_bounded_multiples q 0 B l xs pq primeQ hn hpos he
    (by simpa using fun d dj => Nat.lt_of_le_of_lt (hmax' d dj) hl) hb hb'
  have h0 : n ∉ xs := fun hd => hp' _ hd (by simpa using hpn)
  have h1 : n+1 ∉ xs := fun hd => hq' _ hd (by simpa using hqn)
  obtain ⟨d,hd,hnd⟩ := harmonic_low_member n U xs hn hblock hu hmax' hpos he
  have hleft : d < n := Nat.lt_of_le_of_ne hnd (fun hh => h0 (hh ▸ hd))
  have hright : n+1 < M := Nat.lt_of_le_of_ne hlo (fun hh => h1 (hh.symm ▸ hm))
  exact no_internal_two_omissions xs n hg ⟨d,hd,hleft⟩ ⟨M,hm,hright⟩ h0 h1

#print axioms interval_adjacent_prime_multiples
end Erdos287
