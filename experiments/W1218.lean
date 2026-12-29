module
public import W1217
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1218P : Nat := 172605457
def w1218H : Nat := w1218P^422
def w1218N : Nat := 2*w1218H
def w1218Q : Nat := w1218N-1
def w1218U : Nat := 13590*(w1218Q/5000)
private theorem w1218BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1218BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1218BasePrime503 : Nat.Prime 503 := by norm_num
private theorem w1218BasePrime2383 : Nat.Prime 2383 := by norm_num
private theorem w1218BasePrime172605457 : Nat.Prime 172605457 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,4),(3,2),(503,1),(2383,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1218BasePrime2 | exact w1218BasePrime3 | exact w1218BasePrime503 | exact w1218BasePrime2383
  · decide +kernel
theorem w1218PrimeP : w1218P.Prime := w1218BasePrime172605457
theorem w1218PrimeQ : w1218Q.Prime :=
  companion_pair_pocklington w1218P 422 w1218Q w1218N 3 11550 w1218PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1218Window : intervalExcluded (w1218Q+1) w1218U :=
  prime_power_adjacent_window_both w1218Q 0 w1218P 421 w1218Q w1218U 2 5
    w1218PrimeQ w1218PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1218Complete : intervalExcluded 2 w1218U :=
  intervalExcluded_join _ _ _ _ w1217Complete w1218Window (by decide +kernel)
theorem gap_at_least_three_w1218 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1218U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1218Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1218PrimeQ
#print axioms w1218Window
#print axioms gap_at_least_three_w1218
end Erdos287
