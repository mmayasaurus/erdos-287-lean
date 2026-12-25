module
public import W402
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w403P : Nat := 3287773
def w403H : Nat := w403P^510
def w403N : Nat := 2*w403H
def w403Q : Nat := w403N-1
def w403U : Nat := 13590*(w403Q/5000)
private theorem w403BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w403BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w403BasePrime271 : Nat.Prime 271 := by norm_num
private theorem w403BasePrime337 : Nat.Prime 337 := by norm_num
private theorem w403BasePrime3287773 : Nat.Prime 3287773 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,2),(3,2),(271,1),(337,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w403BasePrime2 | exact w403BasePrime3 | exact w403BasePrime271 | exact w403BasePrime337
  · decide +kernel
theorem w403PrimeP : w403P.Prime := w403BasePrime3287773
theorem w403PrimeQ : w403Q.Prime :=
  companion_pair_pocklington w403P 510 w403Q w403N 3 11043 w403PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w403Window : intervalExcluded (w403Q+1) w403U :=
  prime_power_adjacent_window_both w403Q 0 w403P 509 w403Q w403U 2 5
    w403PrimeQ w403PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w403Complete : intervalExcluded 2 w403U :=
  intervalExcluded_join _ _ _ _ w402Complete w403Window (by decide +kernel)
theorem gap_at_least_three_w403 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w403U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w403Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w403PrimeQ
#print axioms w403Window
#print axioms gap_at_least_three_w403
end Erdos287
