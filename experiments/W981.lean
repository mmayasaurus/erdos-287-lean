module
public import W980
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w981P : Nat := 95266277
def w981H : Nat := w981P^430
def w981N : Nat := 6*w981H
def w981Q : Nat := w981N-1
def w981U : Nat := 13590*(w981Q/5000)
private theorem w981BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w981BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w981BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w981BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w981BasePrime5101 : Nat.Prime 5101 := by norm_num
private theorem w981BasePrime95266277 : Nat.Prime 95266277 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(7,1),(23,1),(29,1),(5101,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w981BasePrime2 | exact w981BasePrime7 | exact w981BasePrime23 | exact w981BasePrime29 | exact w981BasePrime5101
  · decide +kernel
theorem w981PrimeP : w981P.Prime := w981BasePrime95266277
theorem w981PrimeQ : w981Q.Prime :=
  companion_pair_pocklington w981P 430 w981Q w981N 3 11401 w981PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w981Window : intervalExcluded (w981Q+1) w981U :=
  prime_power_adjacent_window_both w981Q 0 w981P 429 w981Q w981U 2 16
    w981PrimeQ w981PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w981Complete : intervalExcluded 2 w981U :=
  intervalExcluded_join _ _ _ _ w980Complete w981Window (by decide +kernel)
theorem gap_at_least_three_w981 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w981U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w981Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w981PrimeQ
#print axioms w981Window
#print axioms gap_at_least_three_w981
end Erdos287
