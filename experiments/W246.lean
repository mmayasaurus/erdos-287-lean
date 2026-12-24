module
public import W245
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w246P : Nat := 5531847367
def w246H : Nat := w246P^338
def w246N : Nat := 6*w246H
def w246Q : Nat := w246N-1
def w246U : Nat := 13590*(w246Q/5000)
private theorem w246BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w246BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w246BasePrime101 : Nat.Prime 101 := by norm_num
private theorem w246BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w246BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w246BasePrime13831 : Nat.Prime 13831 := by norm_num
private theorem w246BasePrime9128461 : Nat.Prime 9128461 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,1),(5,1),(11,1),(13831,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w246BasePrime2 | exact w246BasePrime3 | exact w246BasePrime5 | exact w246BasePrime11 | exact w246BasePrime13831
  · decide +kernel
private theorem w246BasePrime5531847367 : Nat.Prime 5531847367 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(101,1),(9128461,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w246BasePrime2 | exact w246BasePrime3 | exact w246BasePrime101 | exact w246BasePrime9128461
  · decide +kernel
theorem w246PrimeP : w246P.Prime := w246BasePrime5531847367
theorem w246PrimeQ : w246Q.Prime :=
  companion_pair_pocklington w246P 338 w246Q w246N 3 10943 w246PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w246Window : intervalExcluded (w246Q+1) w246U :=
  prime_power_adjacent_window_both w246Q 0 w246P 337 w246Q w246U 2 16
    w246PrimeQ w246PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w246Complete : intervalExcluded 2 w246U :=
  intervalExcluded_join _ _ _ _ w245Complete w246Window (by decide +kernel)
theorem gap_at_least_three_w246 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w246U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w246Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w246PrimeQ
#print axioms w246Window
#print axioms gap_at_least_three_w246
end Erdos287
