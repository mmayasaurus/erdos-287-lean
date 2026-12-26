module
public import W846
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w847P : Nat := 340013263
def w847H : Nat := w847P^399
def w847N : Nat := 2*w847H
def w847Q : Nat := w847N-1
def w847U : Nat := 13590*(w847Q/5000)
private theorem w847BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w847BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w847BasePrime12853 : Nat.Prime 12853 := by norm_num
private theorem w847BasePrime4409 : Nat.Prime 4409 := by norm_num
private theorem w847BasePrime340013263 : Nat.Prime 340013263 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,1),(12853,1),(4409,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w847BasePrime2 | exact w847BasePrime3 | exact w847BasePrime12853 | exact w847BasePrime4409
  · decide +kernel
theorem w847PrimeP : w847P.Prime := w847BasePrime340013263
theorem w847PrimeQ : w847Q.Prime :=
  companion_pair_pocklington w847P 399 w847Q w847N 3 11311 w847PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w847Window : intervalExcluded (w847Q+1) w847U :=
  prime_power_adjacent_window_both w847Q 0 w847P 398 w847Q w847U 2 5
    w847PrimeQ w847PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w847Complete : intervalExcluded 2 w847U :=
  intervalExcluded_join _ _ _ _ w846Complete w847Window (by decide +kernel)
theorem gap_at_least_three_w847 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w847U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w847Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w847PrimeQ
#print axioms w847Window
#print axioms gap_at_least_three_w847
end Erdos287
