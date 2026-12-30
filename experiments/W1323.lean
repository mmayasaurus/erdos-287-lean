module
public import W1322
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1323P : Nat := 1005966593
def w1323H : Nat := w1323P^388
def w1323N : Nat := 6*w1323H
def w1323Q : Nat := w1323N+1
def w1323U : Nat := 13590*(w1323N/5000)
private theorem w1323BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1323BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1323BasePrime327463 : Nat.Prime 327463 := by norm_num
private theorem w1323BasePrime3929557 : Nat.Prime 3929557 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,1),(327463,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1323BasePrime2 | exact w1323BasePrime3 | exact w1323BasePrime327463
  · decide +kernel
private theorem w1323BasePrime1005966593 : Nat.Prime 1005966593 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,8),(3929557,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1323BasePrime2 | exact w1323BasePrime3929557
  · decide +kernel
theorem w1323PrimeP : w1323P.Prime := w1323BasePrime1005966593
theorem w1323PrimeQ : w1323Q.Prime :=
  prime_power_pocklington_fast w1323P 388 w1323Q 2 w1323PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1323Window : intervalExcluded (w1323N+1) w1323U :=
  prime_power_adjacent_window w1323P 387 w1323Q w1323N w1323U 16 2
    w1323PrimeP w1323PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1323Complete : intervalExcluded 2 w1323U :=
  intervalExcluded_join _ _ _ _ w1322Complete w1323Window (by decide +kernel)
theorem gap_at_least_three_w1323 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1323U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1323Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1323PrimeQ
#print axioms w1323Window
#print axioms gap_at_least_three_w1323
end Erdos287
