module
public import W1420
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1421P : Nat := 1660321519
def w1421H : Nat := w1421P^381
def w1421N : Nat := 2*w1421H
def w1421Q : Nat := w1421N-1
def w1421U : Nat := 13590*(w1421Q/5000)
private theorem w1421BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1421BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1421BasePrime79 : Nat.Prime 79 := by norm_num
private theorem w1421BasePrime291899 : Nat.Prime 291899 := by norm_num
private theorem w1421BasePrime276720253 : Nat.Prime 276720253 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(79,1),(291899,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1421BasePrime2 | exact w1421BasePrime3 | exact w1421BasePrime79 | exact w1421BasePrime291899
  · decide +kernel
private theorem w1421BasePrime1660321519 : Nat.Prime 1660321519 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,1),(276720253,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1421BasePrime2 | exact w1421BasePrime3 | exact w1421BasePrime276720253
  · decide +kernel
theorem w1421PrimeP : w1421P.Prime := w1421BasePrime1660321519
theorem w1421PrimeQ : w1421Q.Prime :=
  companion_pair_pocklington w1421P 381 w1421Q w1421N 3 11672 w1421PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1421Window : intervalExcluded (w1421Q+1) w1421U :=
  prime_power_adjacent_window_both w1421Q 0 w1421P 380 w1421Q w1421U 2 5
    w1421PrimeQ w1421PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1421Complete : intervalExcluded 2 w1421U :=
  intervalExcluded_join _ _ _ _ w1420Complete w1421Window (by decide +kernel)
theorem gap_at_least_three_w1421 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1421U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1421Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1421PrimeQ
#print axioms w1421Window
#print axioms gap_at_least_three_w1421
end Erdos287
