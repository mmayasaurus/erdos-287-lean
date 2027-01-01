module
public import W1509
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1510P : Nat := 35351597
def w1510H : Nat := w1510P^467
def w1510N : Nat := 6*w1510H
def w1510Q : Nat := w1510N-1
def w1510U : Nat := 13590*(w1510Q/5000)
private theorem w1510BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1510BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1510BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1510BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1510BasePrime2063 : Nat.Prime 2063 := by norm_num
private theorem w1510BasePrime1262557 : Nat.Prime 1262557 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(17,1),(2063,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1510BasePrime2 | exact w1510BasePrime3 | exact w1510BasePrime17 | exact w1510BasePrime2063
  · decide +kernel
private theorem w1510BasePrime35351597 : Nat.Prime 35351597 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(7,1),(1262557,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1510BasePrime2 | exact w1510BasePrime7 | exact w1510BasePrime1262557
  · decide +kernel
theorem w1510PrimeP : w1510P.Prime := w1510BasePrime35351597
theorem w1510PrimeQ : w1510Q.Prime :=
  companion_pair_pocklington w1510P 467 w1510Q w1510N 3 11714 w1510PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1510Window : intervalExcluded (w1510Q+1) w1510U :=
  prime_power_adjacent_window_both w1510Q 0 w1510P 466 w1510Q w1510U 2 16
    w1510PrimeQ w1510PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1510Complete : intervalExcluded 2 w1510U :=
  intervalExcluded_join _ _ _ _ w1509Complete w1510Window (by decide +kernel)
theorem gap_at_least_three_w1510 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1510U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1510Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1510PrimeQ
#print axioms w1510Window
#print axioms gap_at_least_three_w1510
end Erdos287
