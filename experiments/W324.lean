module
public import W323
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w324P : Nat := 304460323
def w324H : Nat := w324P^390
def w324N : Nat := 6*w324H
def w324Q : Nat := w324N-1
def w324U : Nat := 13590*(w324Q/5000)
private theorem w324BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w324BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w324BasePrime5527 : Nat.Prime 5527 := by norm_num
private theorem w324BasePrime9181 : Nat.Prime 9181 := by norm_num
private theorem w324BasePrime304460323 : Nat.Prime 304460323 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(5527,1),(9181,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w324BasePrime2 | exact w324BasePrime3 | exact w324BasePrime5527 | exact w324BasePrime9181
  · decide +kernel
theorem w324PrimeP : w324P.Prime := w324BasePrime304460323
theorem w324PrimeQ : w324Q.Prime :=
  companion_pair_pocklington w324P 390 w324Q w324N 3 10995 w324PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w324Window : intervalExcluded (w324Q+1) w324U :=
  prime_power_adjacent_window_both w324Q 0 w324P 389 w324Q w324U 2 16
    w324PrimeQ w324PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w324Complete : intervalExcluded 2 w324U :=
  intervalExcluded_join _ _ _ _ w323Complete w324Window (by decide +kernel)
theorem gap_at_least_three_w324 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w324U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w324Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w324PrimeQ
#print axioms w324Window
#print axioms gap_at_least_three_w324
end Erdos287
