module
public import W1327
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1328P : Nat := 424502381
def w1328H : Nat := w1328P^405
def w1328N : Nat := 2*w1328H
def w1328Q : Nat := w1328N+1
def w1328U : Nat := 13590*(w1328N/5000)
private theorem w1328BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1328BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1328BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1328BasePrime257 : Nat.Prime 257 := by norm_num
private theorem w1328BasePrime1877 : Nat.Prime 1877 := by norm_num
private theorem w1328BasePrime10612559 : Nat.Prime 10612559 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(11,1),(257,1),(1877,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1328BasePrime2 | exact w1328BasePrime11 | exact w1328BasePrime257 | exact w1328BasePrime1877
  · decide +kernel
private theorem w1328BasePrime21225119 : Nat.Prime 21225119 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(10612559,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1328BasePrime2 | exact w1328BasePrime10612559
  · decide +kernel
private theorem w1328BasePrime424502381 : Nat.Prime 424502381 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(21225119,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1328BasePrime2 | exact w1328BasePrime5 | exact w1328BasePrime21225119
  · decide +kernel
theorem w1328PrimeP : w1328P.Prime := w1328BasePrime424502381
theorem w1328PrimeQ : w1328Q.Prime :=
  prime_power_pocklington_fast w1328P 405 w1328Q 2 w1328PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1328Window : intervalExcluded (w1328N+1) w1328U :=
  prime_power_adjacent_window w1328P 404 w1328Q w1328N w1328U 5 2
    w1328PrimeP w1328PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1328Complete : intervalExcluded 2 w1328U :=
  intervalExcluded_join _ _ _ _ w1327Complete w1328Window (by decide +kernel)
theorem gap_at_least_three_w1328 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1328U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1328Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1328PrimeQ
#print axioms w1328Window
#print axioms gap_at_least_three_w1328
end Erdos287
