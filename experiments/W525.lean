module
public import W524
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w525P : Nat := 4872187
def w525H : Nat := w525P^500
def w525N : Nat := 6*w525H
def w525Q : Nat := w525N+1
def w525U : Nat := 13590*(w525N/5000)
private theorem w525BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w525BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w525BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w525BasePrime2237 : Nat.Prime 2237 := by norm_num
private theorem w525BasePrime4872187 : Nat.Prime 4872187 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(11,2),(2237,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w525BasePrime2 | exact w525BasePrime3 | exact w525BasePrime11 | exact w525BasePrime2237
  · decide +kernel
theorem w525PrimeP : w525P.Prime := w525BasePrime4872187
theorem w525PrimeQ : w525Q.Prime :=
  prime_power_pocklington_fast w525P 500 w525Q 2 w525PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w525Window : intervalExcluded (w525N+1) w525U :=
  prime_power_adjacent_window w525P 499 w525Q w525N w525U 16 2
    w525PrimeP w525PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w525Complete : intervalExcluded 2 w525U :=
  intervalExcluded_join _ _ _ _ w524Complete w525Window (by decide +kernel)
theorem gap_at_least_three_w525 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w525U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w525Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w525PrimeQ
#print axioms w525Window
#print axioms gap_at_least_three_w525
end Erdos287
