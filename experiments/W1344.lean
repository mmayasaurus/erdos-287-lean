module
public import W1343
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1344P : Nat := 876663521
def w1344H : Nat := w1344P^391
def w1344N : Nat := 6*w1344H
def w1344Q : Nat := w1344N+1
def w1344U : Nat := 13590*(w1344N/5000)
private theorem w1344BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1344BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1344BasePrime449 : Nat.Prime 449 := by norm_num
private theorem w1344BasePrime12203 : Nat.Prime 12203 := by norm_num
private theorem w1344BasePrime876663521 : Nat.Prime 876663521 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,5),(5,1),(449,1),(12203,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1344BasePrime2 | exact w1344BasePrime5 | exact w1344BasePrime449 | exact w1344BasePrime12203
  · decide +kernel
theorem w1344PrimeP : w1344P.Prime := w1344BasePrime876663521
theorem w1344PrimeQ : w1344Q.Prime :=
  prime_power_pocklington_fast w1344P 391 w1344Q 2 w1344PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1344Window : intervalExcluded (w1344N+1) w1344U :=
  prime_power_adjacent_window w1344P 390 w1344Q w1344N w1344U 16 2
    w1344PrimeP w1344PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1344Complete : intervalExcluded 2 w1344U :=
  intervalExcluded_join _ _ _ _ w1343Complete w1344Window (by decide +kernel)
theorem gap_at_least_three_w1344 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1344U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1344Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1344PrimeQ
#print axioms w1344Window
#print axioms gap_at_least_three_w1344
end Erdos287
