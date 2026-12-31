module
public import W1423
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1424P : Nat := 20020617271
def w1424H : Nat := w1424P^341
def w1424N : Nat := 6*w1424H
def w1424Q : Nat := w1424N+1
def w1424U : Nat := 13590*(w1424N/5000)
private theorem w1424BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1424BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1424BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1424BasePrime2357 : Nat.Prime 2357 := by norm_num
private theorem w1424BasePrime94379 : Nat.Prime 94379 := by norm_num
private theorem w1424BasePrime20020617271 : Nat.Prime 20020617271 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(3,2),(5,1),(2357,1),(94379,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1424BasePrime2 | exact w1424BasePrime3 | exact w1424BasePrime5 | exact w1424BasePrime2357 | exact w1424BasePrime94379
  · decide +kernel
theorem w1424PrimeP : w1424P.Prime := w1424BasePrime20020617271
theorem w1424PrimeQ : w1424Q.Prime :=
  prime_power_pocklington_fast w1424P 341 w1424Q 2 w1424PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1424Window : intervalExcluded (w1424N+1) w1424U :=
  prime_power_adjacent_window w1424P 340 w1424Q w1424N w1424U 16 2
    w1424PrimeP w1424PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1424Complete : intervalExcluded 2 w1424U :=
  intervalExcluded_join _ _ _ _ w1423Complete w1424Window (by decide +kernel)
theorem gap_at_least_three_w1424 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1424U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1424Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1424PrimeQ
#print axioms w1424Window
#print axioms gap_at_least_three_w1424
end Erdos287
