module
public import W934
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w935P : Nat := 10995197
def w935H : Nat := w935P^486
def w935N : Nat := 6*w935H
def w935Q : Nat := w935N-1
def w935U : Nat := 13590*(w935Q/5000)
private theorem w935BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w935BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w935BasePrime119513 : Nat.Prime 119513 := by norm_num
private theorem w935BasePrime10995197 : Nat.Prime 10995197 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(23,1),(119513,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w935BasePrime2 | exact w935BasePrime23 | exact w935BasePrime119513
  · decide +kernel
theorem w935PrimeP : w935P.Prime := w935BasePrime10995197
theorem w935PrimeQ : w935Q.Prime :=
  companion_pair_pocklington w935P 486 w935Q w935N 3 11372 w935PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w935Window : intervalExcluded (w935Q+1) w935U :=
  prime_power_adjacent_window_both w935Q 0 w935P 485 w935Q w935U 2 16
    w935PrimeQ w935PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w935Complete : intervalExcluded 2 w935U :=
  intervalExcluded_join _ _ _ _ w934Complete w935Window (by decide +kernel)
theorem gap_at_least_three_w935 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w935U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w935Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w935PrimeQ
#print axioms w935Window
#print axioms gap_at_least_three_w935
end Erdos287
