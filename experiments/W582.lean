module
public import W581
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w582P : Nat := 2972251211191
def w582H : Nat := w582P^269
def w582N : Nat := 8*w582H
def w582Q : Nat := w582N-1
def w582U : Nat := 13590*(w582Q/5000)
private theorem w582BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w582BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w582BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w582BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w582BasePrime53831 : Nat.Prime 53831 := by norm_num
private theorem w582BasePrime80021 : Nat.Prime 80021 := by norm_num
private theorem w582BasePrime2972251211191 : Nat.Prime 2972251211191 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(5,1),(23,1),(53831,1),(80021,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w582BasePrime2 | exact w582BasePrime3 | exact w582BasePrime5 | exact w582BasePrime23 | exact w582BasePrime53831 | exact w582BasePrime80021
  · decide +kernel
theorem w582PrimeP : w582P.Prime := w582BasePrime2972251211191
theorem w582PrimeQ : w582Q.Prime :=
  companion_pair_pocklington w582P 269 w582Q w582N 3 11150 w582PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w582Window : intervalExcluded (w582Q+1) w582U :=
  prime_power_adjacent_window_both w582Q 0 w582P 268 w582Q w582U 2 21
    w582PrimeQ w582PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w582Complete : intervalExcluded 2 w582U :=
  intervalExcluded_join _ _ _ _ w581Complete w582Window (by decide +kernel)
theorem gap_at_least_three_w582 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w582U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w582Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w582PrimeQ
#print axioms w582Window
#print axioms gap_at_least_three_w582
end Erdos287
