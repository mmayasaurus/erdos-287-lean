module
public import W1147
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1148P : Nat := 161566890283
def w1148H : Nat := w1148P^309
def w1148N : Nat := 6*w1148H
def w1148Q : Nat := w1148N-1
def w1148U : Nat := 13590*(w1148Q/5000)
private theorem w1148BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1148BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1148BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1148BasePrime1571 : Nat.Prime 1571 := by norm_num
private theorem w1148BasePrime816217 : Nat.Prime 816217 := by norm_num
private theorem w1148BasePrime161566890283 : Nat.Prime 161566890283 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(7,1),(1571,1),(816217,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1148BasePrime2 | exact w1148BasePrime3 | exact w1148BasePrime7 | exact w1148BasePrime1571 | exact w1148BasePrime816217
  · decide +kernel
theorem w1148PrimeP : w1148P.Prime := w1148BasePrime161566890283
theorem w1148PrimeQ : w1148Q.Prime :=
  companion_pair_pocklington w1148P 309 w1148Q w1148N 3 11509 w1148PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1148Window : intervalExcluded (w1148Q+1) w1148U :=
  prime_power_adjacent_window_both w1148Q 0 w1148P 308 w1148Q w1148U 2 16
    w1148PrimeQ w1148PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1148Complete : intervalExcluded 2 w1148U :=
  intervalExcluded_join _ _ _ _ w1147Complete w1148Window (by decide +kernel)
theorem gap_at_least_three_w1148 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1148U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1148Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1148PrimeQ
#print axioms w1148Window
#print axioms gap_at_least_three_w1148
end Erdos287
