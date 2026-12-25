module
public import W483
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w484P : Nat := 173956487
def w484H : Nat := w484P^405
def w484N : Nat := 6*w484H
def w484Q : Nat := w484N+1
def w484U : Nat := 13590*(w484N/5000)
private theorem w484BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w484BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w484BasePrime691 : Nat.Prime 691 := by norm_num
private theorem w484BasePrime11443 : Nat.Prime 11443 := by norm_num
private theorem w484BasePrime173956487 : Nat.Prime 173956487 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(11,1),(691,1),(11443,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w484BasePrime2 | exact w484BasePrime11 | exact w484BasePrime691 | exact w484BasePrime11443
  · decide +kernel
theorem w484PrimeP : w484P.Prime := w484BasePrime173956487
theorem w484PrimeQ : w484Q.Prime :=
  prime_power_pocklington_fast w484P 405 w484Q 2 w484PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w484Window : intervalExcluded (w484N+1) w484U :=
  prime_power_adjacent_window w484P 404 w484Q w484N w484U 16 2
    w484PrimeP w484PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w484Complete : intervalExcluded 2 w484U :=
  intervalExcluded_join _ _ _ _ w483Complete w484Window (by decide +kernel)
theorem gap_at_least_three_w484 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w484U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w484Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w484PrimeQ
#print axioms w484Window
#print axioms gap_at_least_three_w484
end Erdos287
