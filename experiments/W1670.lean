module
public import W1669
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1670P : Nat := 6550267
def w1670H : Nat := w1670P^522
def w1670N : Nat := 2*w1670H
def w1670Q : Nat := w1670N-1
def w1670U : Nat := 13590*(w1670Q/5000)
private theorem w1670BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1670BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1670BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1670BasePrime109171 : Nat.Prime 109171 := by norm_num
private theorem w1670BasePrime1091711 : Nat.Prime 1091711 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=17) (factorization:=[(2,1),(5,1),(109171,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1670BasePrime2 | exact w1670BasePrime5 | exact w1670BasePrime109171
  · decide +kernel
private theorem w1670BasePrime6550267 : Nat.Prime 6550267 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(1091711,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1670BasePrime2 | exact w1670BasePrime3 | exact w1670BasePrime1091711
  · decide +kernel
theorem w1670PrimeP : w1670P.Prime := w1670BasePrime6550267
theorem w1670PrimeQ : w1670Q.Prime :=
  companion_pair_pocklington w1670P 522 w1670Q w1670N 3 11822 w1670PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1670Window : intervalExcluded (w1670Q+1) w1670U :=
  prime_power_adjacent_window_both w1670Q 0 w1670P 521 w1670Q w1670U 2 5
    w1670PrimeQ w1670PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1670Complete : intervalExcluded 2 w1670U :=
  intervalExcluded_join _ _ _ _ w1669Complete w1670Window (by decide +kernel)
theorem gap_at_least_three_w1670 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1670U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1670Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1670PrimeQ
#print axioms w1670Window
#print axioms gap_at_least_three_w1670
end Erdos287
