module
public import W299
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w300P : Nat := 15795191
def w300H : Nat := w300P^459
def w300N : Nat := 4*w300H
def w300Q : Nat := w300N-1
def w300U : Nat := 13590*(w300Q/5000)
private theorem w300BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w300BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w300BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w300BasePrime109 : Nat.Prime 109 := by norm_num
private theorem w300BasePrime337 : Nat.Prime 337 := by norm_num
private theorem w300BasePrime15795191 : Nat.Prime 15795191 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(5,1),(43,1),(109,1),(337,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w300BasePrime2 | exact w300BasePrime5 | exact w300BasePrime43 | exact w300BasePrime109 | exact w300BasePrime337
  · decide +kernel
theorem w300PrimeP : w300P.Prime := w300BasePrime15795191
theorem w300PrimeQ : w300Q.Prime :=
  companion_pair_pocklington w300P 459 w300Q w300N 3 10980 w300PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w300Window : intervalExcluded (w300Q+1) w300U :=
  prime_power_adjacent_window_both w300Q 0 w300P 458 w300Q w300U 2 10
    w300PrimeQ w300PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w300Complete : intervalExcluded 2 w300U :=
  intervalExcluded_join _ _ _ _ w299Complete w300Window (by decide +kernel)
theorem gap_at_least_three_w300 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w300U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w300Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w300PrimeQ
#print axioms w300Window
#print axioms gap_at_least_three_w300
end Erdos287
