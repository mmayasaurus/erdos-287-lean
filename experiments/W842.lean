module
public import W841
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w842P : Nat := 23223227
def w842H : Nat := w842P^462
def w842N : Nat := 4*w842H
def w842Q : Nat := w842N+1
def w842U : Nat := 13590*(w842N/5000)
private theorem w842BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w842BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w842BasePrime59 : Nat.Prime 59 := by norm_num
private theorem w842BasePrime15139 : Nat.Prime 15139 := by norm_num
private theorem w842BasePrime23223227 : Nat.Prime 23223227 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(13,1),(59,1),(15139,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w842BasePrime2 | exact w842BasePrime13 | exact w842BasePrime59 | exact w842BasePrime15139
  · decide +kernel
theorem w842PrimeP : w842P.Prime := w842BasePrime23223227
theorem w842PrimeQ : w842Q.Prime :=
  prime_power_pocklington_fast w842P 462 w842Q 2 w842PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w842Window : intervalExcluded (w842N+1) w842U :=
  prime_power_adjacent_window w842P 461 w842Q w842N w842U 10 2
    w842PrimeP w842PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w842Complete : intervalExcluded 2 w842U :=
  intervalExcluded_join _ _ _ _ w841Complete w842Window (by decide +kernel)
theorem gap_at_least_three_w842 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w842U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w842Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w842PrimeQ
#print axioms w842Window
#print axioms gap_at_least_three_w842
end Erdos287
