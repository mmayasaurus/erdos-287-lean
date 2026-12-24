module
public import W213
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w214P : Nat := 1500219899
def w214H : Nat := w214P^358
def w214N : Nat := 6*w214H
def w214Q : Nat := w214N+1
def w214U : Nat := 13590*(w214N/5000)
private theorem w214BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w214BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w214BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w214BasePrime131 : Nat.Prime 131 := by norm_num
private theorem w214BasePrime30137 : Nat.Prime 30137 := by norm_num
private theorem w214BasePrime39479471 : Nat.Prime 39479471 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(5,1),(131,1),(30137,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w214BasePrime2 | exact w214BasePrime5 | exact w214BasePrime131 | exact w214BasePrime30137
  · decide +kernel
private theorem w214BasePrime1500219899 : Nat.Prime 1500219899 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(19,1),(39479471,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w214BasePrime2 | exact w214BasePrime19 | exact w214BasePrime39479471
  · decide +kernel
theorem w214PrimeP : w214P.Prime := w214BasePrime1500219899
theorem w214PrimeQ : w214Q.Prime :=
  prime_power_pocklington_fast w214P 358 w214Q 2 w214PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w214Window : intervalExcluded (w214N+1) w214U :=
  prime_power_adjacent_window w214P 357 w214Q w214N w214U 16 2
    w214PrimeP w214PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w214Complete : intervalExcluded 2 w214U :=
  intervalExcluded_join _ _ _ _ w213Complete w214Window (by decide +kernel)
theorem gap_at_least_three_w214 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w214U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w214Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w214PrimeQ
#print axioms w214Window
#print axioms gap_at_least_three_w214
end Erdos287
