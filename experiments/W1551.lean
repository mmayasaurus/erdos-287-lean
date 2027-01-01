module
public import W1550
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1551P : Nat := 1691195622353
def w1551H : Nat := w1551P^289
def w1551N : Nat := 10*w1551H
def w1551Q : Nat := w1551N-1
def w1551U : Nat := 13590*(w1551Q/5000)
private theorem w1551BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1551BasePrime97 : Nat.Prime 97 := by norm_num
private theorem w1551BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1551BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1551BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1551BasePrime263 : Nat.Prime 263 := by norm_num
private theorem w1551BasePrime1973 : Nat.Prime 1973 := by norm_num
private theorem w1551BasePrime1089687901 : Nat.Prime 1089687901 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(5,2),(7,1),(263,1),(1973,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1551BasePrime2 | exact w1551BasePrime3 | exact w1551BasePrime5 | exact w1551BasePrime7 | exact w1551BasePrime263 | exact w1551BasePrime1973
  · decide +kernel
private theorem w1551BasePrime1691195622353 : Nat.Prime 1691195622353 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(97,1),(1089687901,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1551BasePrime2 | exact w1551BasePrime97 | exact w1551BasePrime1089687901
  · decide +kernel
theorem w1551PrimeP : w1551P.Prime := w1551BasePrime1691195622353
theorem w1551PrimeQ : w1551Q.Prime :=
  companion_pair_pocklington w1551P 289 w1551Q w1551N 5 11744 w1551PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1551Window : intervalExcluded (w1551Q+1) w1551U :=
  prime_power_adjacent_window_both w1551Q 0 w1551P 288 w1551Q w1551U 2 27
    w1551PrimeQ w1551PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1551Complete : intervalExcluded 2 w1551U :=
  intervalExcluded_join _ _ _ _ w1550Complete w1551Window (by decide +kernel)
theorem gap_at_least_three_w1551 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1551U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1551Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1551PrimeQ
#print axioms w1551Window
#print axioms gap_at_least_three_w1551
end Erdos287
