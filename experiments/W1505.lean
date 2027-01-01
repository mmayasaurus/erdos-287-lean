module
public import W1504
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1505P : Nat := 12612387354773
def w1505H : Nat := w1505P^269
def w1505N : Nat := 6*w1505H
def w1505Q : Nat := w1505N+1
def w1505U : Nat := 13590*(w1505N/5000)
private theorem w1505BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1505BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1505BasePrime7877 : Nat.Prime 7877 := by norm_num
private theorem w1505BasePrime20369 : Nat.Prime 20369 := by norm_num
private theorem w1505BasePrime185476284629 : Nat.Prime 185476284629 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(17,2),(7877,1),(20369,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1505BasePrime2 | exact w1505BasePrime17 | exact w1505BasePrime7877 | exact w1505BasePrime20369
  · decide +kernel
private theorem w1505BasePrime12612387354773 : Nat.Prime 12612387354773 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(17,1),(185476284629,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1505BasePrime2 | exact w1505BasePrime17 | exact w1505BasePrime185476284629
  · decide +kernel
theorem w1505PrimeP : w1505P.Prime := w1505BasePrime12612387354773
theorem w1505PrimeQ : w1505Q.Prime :=
  prime_power_pocklington_fast w1505P 269 w1505Q 2 w1505PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1505Window : intervalExcluded (w1505N+1) w1505U :=
  prime_power_adjacent_window w1505P 268 w1505Q w1505N w1505U 16 2
    w1505PrimeP w1505PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1505Complete : intervalExcluded 2 w1505U :=
  intervalExcluded_join _ _ _ _ w1504Complete w1505Window (by decide +kernel)
theorem gap_at_least_three_w1505 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1505U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1505Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1505PrimeQ
#print axioms w1505Window
#print axioms gap_at_least_three_w1505
end Erdos287
