module
public import W1255
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1256P : Nat := 78668693
def w1256H : Nat := w1256P^441
def w1256N : Nat := 4*w1256H
def w1256Q : Nat := w1256N-1
def w1256U : Nat := 13590*(w1256Q/5000)
private theorem w1256BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1256BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1256BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1256BasePrime137 : Nat.Prime 137 := by norm_num
private theorem w1256BasePrime1709 : Nat.Prime 1709 := by norm_num
private theorem w1256BasePrime19667173 : Nat.Prime 19667173 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(7,1),(137,1),(1709,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1256BasePrime2 | exact w1256BasePrime3 | exact w1256BasePrime7 | exact w1256BasePrime137 | exact w1256BasePrime1709
  · decide +kernel
private theorem w1256BasePrime78668693 : Nat.Prime 78668693 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(19667173,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1256BasePrime2 | exact w1256BasePrime19667173
  · decide +kernel
theorem w1256PrimeP : w1256P.Prime := w1256BasePrime78668693
theorem w1256PrimeQ : w1256Q.Prime :=
  companion_pair_pocklington w1256P 441 w1256Q w1256N 4 11571 w1256PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1256Window : intervalExcluded (w1256Q+1) w1256U :=
  prime_power_adjacent_window_both w1256Q 0 w1256P 440 w1256Q w1256U 2 10
    w1256PrimeQ w1256PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1256Complete : intervalExcluded 2 w1256U :=
  intervalExcluded_join _ _ _ _ w1255Complete w1256Window (by decide +kernel)
theorem gap_at_least_three_w1256 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1256U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1256Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1256PrimeQ
#print axioms w1256Window
#print axioms gap_at_least_three_w1256
end Erdos287
