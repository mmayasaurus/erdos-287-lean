module
public import W322
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w323P : Nat := 79073177
def w323H : Nat := w323P^419
def w323N : Nat := 2*w323H
def w323Q : Nat := w323N+1
def w323U : Nat := 13590*(w323N/5000)
private theorem w323BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w323BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w323BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w323BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w323BasePrime2311 : Nat.Prime 2311 := by norm_num
private theorem w323BasePrime79073177 : Nat.Prime 79073177 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(7,1),(13,1),(47,1),(2311,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w323BasePrime2 | exact w323BasePrime7 | exact w323BasePrime13 | exact w323BasePrime47 | exact w323BasePrime2311
  · decide +kernel
theorem w323PrimeP : w323P.Prime := w323BasePrime79073177
theorem w323PrimeQ : w323Q.Prime :=
  prime_power_pocklington_fast w323P 419 w323Q 2 w323PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w323Window : intervalExcluded (w323N+1) w323U :=
  prime_power_adjacent_window w323P 418 w323Q w323N w323U 5 2
    w323PrimeP w323PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w323Complete : intervalExcluded 2 w323U :=
  intervalExcluded_join _ _ _ _ w322Complete w323Window (by decide +kernel)
theorem gap_at_least_three_w323 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w323U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w323Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w323PrimeQ
#print axioms w323Window
#print axioms gap_at_least_three_w323
end Erdos287
