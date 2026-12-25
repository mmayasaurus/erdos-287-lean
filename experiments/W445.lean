module
public import W444
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w445P : Nat := 807739601
def w445H : Nat := w445P^374
def w445N : Nat := 2*w445H
def w445Q : Nat := w445N-1
def w445U : Nat := 13590*(w445Q/5000)
private theorem w445BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w445BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w445BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w445BasePrime54577 : Nat.Prime 54577 := by norm_num
private theorem w445BasePrime807739601 : Nat.Prime 807739601 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(5,2),(37,1),(54577,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w445BasePrime2 | exact w445BasePrime5 | exact w445BasePrime37 | exact w445BasePrime54577
  · decide +kernel
theorem w445PrimeP : w445P.Prime := w445BasePrime807739601
theorem w445PrimeQ : w445Q.Prime :=
  companion_pair_pocklington w445P 374 w445Q w445N 5 11069 w445PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w445Window : intervalExcluded (w445Q+1) w445U :=
  prime_power_adjacent_window_both w445Q 0 w445P 373 w445Q w445U 2 5
    w445PrimeQ w445PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w445Complete : intervalExcluded 2 w445U :=
  intervalExcluded_join _ _ _ _ w444Complete w445Window (by decide +kernel)
theorem gap_at_least_three_w445 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w445U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w445Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w445PrimeQ
#print axioms w445Window
#print axioms gap_at_least_three_w445
end Erdos287
