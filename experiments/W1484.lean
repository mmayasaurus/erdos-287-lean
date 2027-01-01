module
public import W1483
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1484P : Nat := 72192691
def w1484H : Nat := w1484P^448
def w1484N : Nat := 6*w1484H
def w1484Q : Nat := w1484N+1
def w1484U : Nat := 13590*(w1484N/5000)
private theorem w1484BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1484BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1484BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1484BasePrime802141 : Nat.Prime 802141 := by norm_num
private theorem w1484BasePrime72192691 : Nat.Prime 72192691 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(5,1),(802141,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1484BasePrime2 | exact w1484BasePrime3 | exact w1484BasePrime5 | exact w1484BasePrime802141
  · decide +kernel
theorem w1484PrimeP : w1484P.Prime := w1484BasePrime72192691
theorem w1484PrimeQ : w1484Q.Prime :=
  prime_power_pocklington_fast w1484P 448 w1484Q 2 w1484PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1484Window : intervalExcluded (w1484N+1) w1484U :=
  prime_power_adjacent_window w1484P 447 w1484Q w1484N w1484U 16 2
    w1484PrimeP w1484PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1484Complete : intervalExcluded 2 w1484U :=
  intervalExcluded_join _ _ _ _ w1483Complete w1484Window (by decide +kernel)
theorem gap_at_least_three_w1484 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1484U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1484Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1484PrimeQ
#print axioms w1484Window
#print axioms gap_at_least_three_w1484
end Erdos287
