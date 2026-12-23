module
public import EndpointRowFamily
@[expose] public section
namespace Erdos287
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

theorem endpoint_family_90619_25 (t : Nat) (xs : List Nat)
    (hg : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 0 < d) (he : numer xs = denom xs)
    (hmax : ∀ d ∈ xs, d ≤ 25*90619^(t+1)) (hmem : 25*90619^(t+1) ∈ xs) : False := by
  apply endpoint_row_family 90619 25 26771144400 t xs
  · exact ⟨by decide, by
      intro d hd h1 h2
      have hp : Nat.Prime 90619 := by norm_num
      rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega⟩
  · exact hg
  · exact hpos
  · exact he
  · exact hmax
  · exact hmem
  · decide +kernel
  · decide +kernel

theorem endpoint_90619_row_not_empty :
    [1,2,4,9,11,14,15,16,17] ∈ choices (List.range' 1 25) ∧
    90619 ∣ ([1,2,4,9,11,14,15,16,17].map (fun k : Nat => 26771144400/k)).sum := by
  constructor
  · apply mem_choices_of_sublist
    decide +kernel
  · decide +kernel
#print axioms endpoint_family_90619_25
#print axioms endpoint_90619_row_not_empty
end Erdos287
