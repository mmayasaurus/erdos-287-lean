module
public import EndpointRowFamily
@[expose] public section
namespace Erdos287
set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem endpoint_family_six_primes (p t : Nat) (xs : List Nat)
    (hp : p = 31 ∨ p = 47 ∨ p = 61)
    (hg : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 0 < d) (he : numer xs = denom xs)
    (hmax : ∀ d ∈ xs, d ≤ 6*p^(t+1)) (hmem : 6*p^(t+1) ∈ xs) : False := by
  apply endpoint_row_family p 6 60 t xs
  · have hprime : Nat.Prime p := by rcases hp with rfl | rfl | rfl <;> norm_num
    exact ⟨hprime.one_lt, by intro d hd h1 h2; rcases (Nat.dvd_prime hprime).mp hd with h | h <;> omega⟩
  · exact hg
  · exact hpos
  · exact he
  · exact hmax
  · exact hmem
  · decide +kernel
  · rcases hp with rfl | rfl | rfl <;> decide +kernel
#print axioms endpoint_family_six_primes
end Erdos287
