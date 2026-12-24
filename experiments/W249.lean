module
public import W248
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w249P : Nat := 1789898731
def w249H : Nat := w249P^356
def w249N : Nat := 8*w249H
def w249Q : Nat := w249N-1
def w249U : Nat := 13590*(w249Q/5000)
private theorem w249BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w249BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w249BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w249BasePrime613 : Nat.Prime 613 := by norm_num
private theorem w249BasePrime9733 : Nat.Prime 9733 := by norm_num
private theorem w249BasePrime59663291 : Nat.Prime 59663291 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(613,1),(9733,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w249BasePrime2 | exact w249BasePrime5 | exact w249BasePrime613 | exact w249BasePrime9733
  · decide +kernel
private theorem w249BasePrime1789898731 : Nat.Prime 1789898731 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(5,1),(59663291,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w249BasePrime2 | exact w249BasePrime3 | exact w249BasePrime5 | exact w249BasePrime59663291
  · decide +kernel
theorem w249PrimeP : w249P.Prime := w249BasePrime1789898731
theorem w249PrimeQ : w249Q.Prime :=
  companion_pair_pocklington w249P 356 w249Q w249N 3 10947 w249PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w249Window : intervalExcluded (w249Q+1) w249U :=
  prime_power_adjacent_window_both w249Q 0 w249P 355 w249Q w249U 2 21
    w249PrimeQ w249PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w249Complete : intervalExcluded 2 w249U :=
  intervalExcluded_join _ _ _ _ w248Complete w249Window (by decide +kernel)
theorem gap_at_least_three_w249 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w249U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w249Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w249PrimeQ
#print axioms w249Window
#print axioms gap_at_least_three_w249
end Erdos287
