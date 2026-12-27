module
public import W1021
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1022P : Nat := 50180329489967
def w1022H : Nat := w1022P^251
def w1022N : Nat := 4*w1022H
def w1022Q : Nat := w1022N-1
def w1022U : Nat := 13590*(w1022Q/5000)
private theorem w1022BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1022BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1022BasePrime53 : Nat.Prime 53 := by norm_num
private theorem w1022BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1022BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1022BasePrime379 : Nat.Prime 379 := by norm_num
private theorem w1022BasePrime55411 : Nat.Prime 55411 := by norm_num
private theorem w1022BasePrime36415333447 : Nat.Prime 36415333447 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(17,2),(379,1),(55411,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1022BasePrime2 | exact w1022BasePrime3 | exact w1022BasePrime17 | exact w1022BasePrime379 | exact w1022BasePrime55411
  · decide +kernel
private theorem w1022BasePrime50180329489967 : Nat.Prime 50180329489967 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(13,1),(53,1),(36415333447,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1022BasePrime2 | exact w1022BasePrime13 | exact w1022BasePrime53 | exact w1022BasePrime36415333447
  · decide +kernel
theorem w1022PrimeP : w1022P.Prime := w1022BasePrime50180329489967
theorem w1022PrimeQ : w1022Q.Prime :=
  companion_pair_pocklington w1022P 251 w1022Q w1022N 4 11427 w1022PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1022Window : intervalExcluded (w1022Q+1) w1022U :=
  prime_power_adjacent_window_both w1022Q 0 w1022P 250 w1022Q w1022U 2 10
    w1022PrimeQ w1022PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1022Complete : intervalExcluded 2 w1022U :=
  intervalExcluded_join _ _ _ _ w1021Complete w1022Window (by decide +kernel)
theorem gap_at_least_three_w1022 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1022U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1022Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1022PrimeQ
#print axioms w1022Window
#print axioms gap_at_least_three_w1022
end Erdos287
