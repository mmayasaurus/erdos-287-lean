module
public import W648
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w649P : Nat := 10154275017349
def w649H : Nat := w649P^259
def w649N : Nat := 2*w649H
def w649Q : Nat := w649N-1
def w649U : Nat := 13590*(w649Q/5000)
private theorem w649BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w649BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w649BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w649BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w649BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w649BasePrime101 : Nat.Prime 101 := by norm_num
private theorem w649BasePrime90371 : Nat.Prime 90371 := by norm_num
private theorem w649BasePrime255569189 : Nat.Prime 255569189 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(7,1),(101,1),(90371,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w649BasePrime2 | exact w649BasePrime7 | exact w649BasePrime101 | exact w649BasePrime90371
  · decide +kernel
private theorem w649BasePrime10154275017349 : Nat.Prime 10154275017349 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,1),(7,1),(11,1),(43,1),(255569189,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w649BasePrime2 | exact w649BasePrime3 | exact w649BasePrime7 | exact w649BasePrime11 | exact w649BasePrime43 | exact w649BasePrime255569189
  · decide +kernel
theorem w649PrimeP : w649P.Prime := w649BasePrime10154275017349
theorem w649PrimeQ : w649Q.Prime :=
  companion_pair_pocklington w649P 259 w649Q w649N 3 11193 w649PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w649Window : intervalExcluded (w649Q+1) w649U :=
  prime_power_adjacent_window_both w649Q 0 w649P 258 w649Q w649U 2 5
    w649PrimeQ w649PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w649Complete : intervalExcluded 2 w649U :=
  intervalExcluded_join _ _ _ _ w648Complete w649Window (by decide +kernel)
theorem gap_at_least_three_w649 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w649U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w649Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w649PrimeQ
#print axioms w649Window
#print axioms gap_at_least_three_w649
end Erdos287
