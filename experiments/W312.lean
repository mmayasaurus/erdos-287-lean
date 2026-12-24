module
public import W311
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w312P : Nat := 5320556977
def w312H : Nat := w312P^340
def w312N : Nat := 2*w312H
def w312Q : Nat := w312N-1
def w312U : Nat := 13590*(w312Q/5000)
private theorem w312BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w312BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w312BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w312BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w312BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w312BasePrime61 : Nat.Prime 61 := by norm_num
private theorem w312BasePrime509 : Nat.Prime 509 := by norm_num
private theorem w312BasePrime15834991 : Nat.Prime 15834991 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,1),(5,1),(17,1),(61,1),(509,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w312BasePrime2 | exact w312BasePrime3 | exact w312BasePrime5 | exact w312BasePrime17 | exact w312BasePrime61 | exact w312BasePrime509
  · decide +kernel
private theorem w312BasePrime5320556977 : Nat.Prime 5320556977 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,4),(3,1),(7,1),(15834991,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w312BasePrime2 | exact w312BasePrime3 | exact w312BasePrime7 | exact w312BasePrime15834991
  · decide +kernel
theorem w312PrimeP : w312P.Prime := w312BasePrime5320556977
theorem w312PrimeQ : w312Q.Prime :=
  companion_pair_pocklington w312P 340 w312Q w312N 17 10988 w312PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w312Window : intervalExcluded (w312Q+1) w312U :=
  prime_power_adjacent_window_both w312Q 0 w312P 339 w312Q w312U 2 5
    w312PrimeQ w312PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w312Complete : intervalExcluded 2 w312U :=
  intervalExcluded_join _ _ _ _ w311Complete w312Window (by decide +kernel)
theorem gap_at_least_three_w312 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w312U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w312Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w312PrimeQ
#print axioms w312Window
#print axioms gap_at_least_three_w312
end Erdos287
