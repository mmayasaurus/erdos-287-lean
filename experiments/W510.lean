module
public import W509
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w510P : Nat := 3257171
def w510H : Nat := w510P^513
def w510N : Nat := 4*w510H
def w510Q : Nat := w510N-1
def w510U : Nat := 13590*(w510Q/5000)
private theorem w510BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w510BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w510BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w510BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w510BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w510BasePrime79 : Nat.Prime 79 := by norm_num
private theorem w510BasePrime3257171 : Nat.Prime 3257171 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(7,1),(19,1),(31,1),(79,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w510BasePrime2 | exact w510BasePrime5 | exact w510BasePrime7 | exact w510BasePrime19 | exact w510BasePrime31 | exact w510BasePrime79
  · decide +kernel
theorem w510PrimeP : w510P.Prime := w510BasePrime3257171
theorem w510PrimeQ : w510Q.Prime :=
  companion_pair_pocklington w510P 513 w510Q w510N 3 11102 w510PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w510Window : intervalExcluded (w510Q+1) w510U :=
  prime_power_adjacent_window_both w510Q 0 w510P 512 w510Q w510U 2 10
    w510PrimeQ w510PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w510Complete : intervalExcluded 2 w510U :=
  intervalExcluded_join _ _ _ _ w509Complete w510Window (by decide +kernel)
theorem gap_at_least_three_w510 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w510U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w510Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w510PrimeQ
#print axioms w510Window
#print axioms gap_at_least_three_w510
end Erdos287
