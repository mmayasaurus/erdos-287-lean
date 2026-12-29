module
public import W1225
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1226P : Nat := 71531886320351
def w1226H : Nat := w1226P^251
def w1226N : Nat := 4*w1226H
def w1226Q : Nat := w1226N-1
def w1226U : Nat := 13590*(w1226Q/5000)
private theorem w1226BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1226BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1226BasePrime179 : Nat.Prime 179 := by norm_num
private theorem w1226BasePrime233 : Nat.Prime 233 := by norm_num
private theorem w1226BasePrime877 : Nat.Prime 877 := by norm_num
private theorem w1226BasePrime39113 : Nat.Prime 39113 := by norm_num
private theorem w1226BasePrime71531886320351 : Nat.Prime 71531886320351 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,1),(5,2),(179,1),(233,1),(877,1),(39113,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1226BasePrime2 | exact w1226BasePrime5 | exact w1226BasePrime179 | exact w1226BasePrime233 | exact w1226BasePrime877 | exact w1226BasePrime39113
  · decide +kernel
theorem w1226PrimeP : w1226P.Prime := w1226BasePrime71531886320351
theorem w1226PrimeQ : w1226Q.Prime :=
  companion_pair_pocklington w1226P 251 w1226Q w1226N 3 11555 w1226PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1226Window : intervalExcluded (w1226Q+1) w1226U :=
  prime_power_adjacent_window_both w1226Q 0 w1226P 250 w1226Q w1226U 2 10
    w1226PrimeQ w1226PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1226Complete : intervalExcluded 2 w1226U :=
  intervalExcluded_join _ _ _ _ w1225Complete w1226Window (by decide +kernel)
theorem gap_at_least_three_w1226 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1226U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1226Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1226PrimeQ
#print axioms w1226Window
#print axioms gap_at_least_three_w1226
end Erdos287
