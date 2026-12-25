module
public import W343
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w344P : Nat := 470891923
def w344H : Nat := w344P^382
def w344N : Nat := 4*w344H
def w344Q : Nat := w344N+1
def w344U : Nat := 13590*(w344N/5000)
private theorem w344BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w344BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w344BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w344BasePrime81667 : Nat.Prime 81667 := by norm_num
private theorem w344BasePrime470891923 : Nat.Prime 470891923 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(31,2),(81667,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w344BasePrime2 | exact w344BasePrime3 | exact w344BasePrime31 | exact w344BasePrime81667
  · decide +kernel
theorem w344PrimeP : w344P.Prime := w344BasePrime470891923
theorem w344PrimeQ : w344Q.Prime :=
  prime_power_pocklington_fast w344P 382 w344Q 2 w344PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w344Window : intervalExcluded (w344N+1) w344U :=
  prime_power_adjacent_window w344P 381 w344Q w344N w344U 10 2
    w344PrimeP w344PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w344Complete : intervalExcluded 2 w344U :=
  intervalExcluded_join _ _ _ _ w343Complete w344Window (by decide +kernel)
theorem gap_at_least_three_w344 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w344U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w344Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w344PrimeQ
#print axioms w344Window
#print axioms gap_at_least_three_w344
end Erdos287
