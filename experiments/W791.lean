module
public import W790
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w791P : Nat := 62950339
def w791H : Nat := w791P^435
def w791N : Nat := 6*w791H
def w791Q : Nat := w791N-1
def w791U : Nat := 13590*(w791Q/5000)
private theorem w791BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w791BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w791BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w791BasePrime105977 : Nat.Prime 105977 := by norm_num
private theorem w791BasePrime62950339 : Nat.Prime 62950339 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,3),(11,1),(105977,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w791BasePrime2 | exact w791BasePrime3 | exact w791BasePrime11 | exact w791BasePrime105977
  · decide +kernel
theorem w791PrimeP : w791P.Prime := w791BasePrime62950339
theorem w791PrimeQ : w791Q.Prime :=
  companion_pair_pocklington w791P 435 w791Q w791N 3 11274 w791PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w791Window : intervalExcluded (w791Q+1) w791U :=
  prime_power_adjacent_window_both w791Q 0 w791P 434 w791Q w791U 2 16
    w791PrimeQ w791PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w791Complete : intervalExcluded 2 w791U :=
  intervalExcluded_join _ _ _ _ w790Complete w791Window (by decide +kernel)
theorem gap_at_least_three_w791 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w791U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w791Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w791PrimeQ
#print axioms w791Window
#print axioms gap_at_least_three_w791
end Erdos287
