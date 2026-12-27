module
public import W1023
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1024P : Nat := 16206433
def w1024H : Nat := w1024P^477
def w1024N : Nat := 6*w1024H
def w1024Q : Nat := w1024N+1
def w1024U : Nat := 13590*(w1024N/5000)
private theorem w1024BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1024BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1024BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1024BasePrime103 : Nat.Prime 103 := by norm_num
private theorem w1024BasePrime149 : Nat.Prime 149 := by norm_num
private theorem w1024BasePrime16206433 : Nat.Prime 16206433 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,5),(3,1),(11,1),(103,1),(149,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1024BasePrime2 | exact w1024BasePrime3 | exact w1024BasePrime11 | exact w1024BasePrime103 | exact w1024BasePrime149
  · decide +kernel
theorem w1024PrimeP : w1024P.Prime := w1024BasePrime16206433
theorem w1024PrimeQ : w1024Q.Prime :=
  prime_power_pocklington_fast w1024P 477 w1024Q 2 w1024PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1024Window : intervalExcluded (w1024N+1) w1024U :=
  prime_power_adjacent_window w1024P 476 w1024Q w1024N w1024U 16 2
    w1024PrimeP w1024PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1024Complete : intervalExcluded 2 w1024U :=
  intervalExcluded_join _ _ _ _ w1023Complete w1024Window (by decide +kernel)
theorem gap_at_least_three_w1024 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1024U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1024Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1024PrimeQ
#print axioms w1024Window
#print axioms gap_at_least_three_w1024
end Erdos287
