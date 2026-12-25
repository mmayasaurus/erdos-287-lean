module
public import W403
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w404P : Nat := 101562237823
def w404H : Nat := w404P^302
def w404N : Nat := 2*w404H
def w404Q : Nat := w404N-1
def w404U : Nat := 13590*(w404Q/5000)
private theorem w404BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w404BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w404BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w404BasePrime53 : Nat.Prime 53 := by norm_num
private theorem w404BasePrime347 : Nat.Prime 347 := by norm_num
private theorem w404BasePrime457 : Nat.Prime 457 := by norm_num
private theorem w404BasePrime890896823 : Nat.Prime 890896823 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(53,2),(347,1),(457,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w404BasePrime2 | exact w404BasePrime53 | exact w404BasePrime347 | exact w404BasePrime457
  · decide +kernel
private theorem w404BasePrime101562237823 : Nat.Prime 101562237823 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(19,1),(890896823,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w404BasePrime2 | exact w404BasePrime3 | exact w404BasePrime19 | exact w404BasePrime890896823
  · decide +kernel
theorem w404PrimeP : w404P.Prime := w404BasePrime101562237823
theorem w404PrimeQ : w404Q.Prime :=
  companion_pair_pocklington w404P 302 w404Q w404N 3 11045 w404PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w404Window : intervalExcluded (w404Q+1) w404U :=
  prime_power_adjacent_window_both w404Q 0 w404P 301 w404Q w404U 2 5
    w404PrimeQ w404PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w404Complete : intervalExcluded 2 w404U :=
  intervalExcluded_join _ _ _ _ w403Complete w404Window (by decide +kernel)
theorem gap_at_least_three_w404 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w404U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w404Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w404PrimeQ
#print axioms w404Window
#print axioms gap_at_least_three_w404
end Erdos287
