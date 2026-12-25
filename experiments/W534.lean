module
public import W533
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w534P : Nat := 49308647
def w534H : Nat := w534P^435
def w534N : Nat := 2*w534H
def w534Q : Nat := w534N+1
def w534U : Nat := 13590*(w534N/5000)
private theorem w534BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w534BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w534BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w534BasePrime160093 : Nat.Prime 160093 := by norm_num
private theorem w534BasePrime24654323 : Nat.Prime 24654323 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(7,1),(11,1),(160093,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w534BasePrime2 | exact w534BasePrime7 | exact w534BasePrime11 | exact w534BasePrime160093
  · decide +kernel
private theorem w534BasePrime49308647 : Nat.Prime 49308647 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(24654323,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w534BasePrime2 | exact w534BasePrime24654323
  · decide +kernel
theorem w534PrimeP : w534P.Prime := w534BasePrime49308647
theorem w534PrimeQ : w534Q.Prime :=
  prime_power_pocklington_fast w534P 435 w534Q 2 w534PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w534Window : intervalExcluded (w534N+1) w534U :=
  prime_power_adjacent_window w534P 434 w534Q w534N w534U 5 2
    w534PrimeP w534PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w534Complete : intervalExcluded 2 w534U :=
  intervalExcluded_join _ _ _ _ w533Complete w534Window (by decide +kernel)
theorem gap_at_least_three_w534 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w534U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w534Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w534PrimeQ
#print axioms w534Window
#print axioms gap_at_least_three_w534
end Erdos287
