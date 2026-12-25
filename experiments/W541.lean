module
public import W540
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w541P : Nat := 10571694642167
def w541H : Nat := w541P^257
def w541N : Nat := 6*w541H
def w541Q : Nat := w541N-1
def w541U : Nat := 13590*(w541Q/5000)
private theorem w541BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w541BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w541BasePrime3187 : Nat.Prime 3187 := by norm_num
private theorem w541BasePrime4373 : Nat.Prime 4373 := by norm_num
private theorem w541BasePrime27091 : Nat.Prime 27091 := by norm_num
private theorem w541BasePrime236937887 : Nat.Prime 236937887 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(4373,1),(27091,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w541BasePrime2 | exact w541BasePrime4373 | exact w541BasePrime27091
  · decide +kernel
private theorem w541BasePrime10571694642167 : Nat.Prime 10571694642167 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(7,1),(3187,1),(236937887,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w541BasePrime2 | exact w541BasePrime7 | exact w541BasePrime3187 | exact w541BasePrime236937887
  · decide +kernel
theorem w541PrimeP : w541P.Prime := w541BasePrime10571694642167
theorem w541PrimeQ : w541Q.Prime :=
  companion_pair_pocklington w541P 257 w541Q w541N 4 11123 w541PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w541Window : intervalExcluded (w541Q+1) w541U :=
  prime_power_adjacent_window_both w541Q 0 w541P 256 w541Q w541U 2 16
    w541PrimeQ w541PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w541Complete : intervalExcluded 2 w541U :=
  intervalExcluded_join _ _ _ _ w540Complete w541Window (by decide +kernel)
theorem gap_at_least_three_w541 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w541U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w541Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w541PrimeQ
#print axioms w541Window
#print axioms gap_at_least_three_w541
end Erdos287
