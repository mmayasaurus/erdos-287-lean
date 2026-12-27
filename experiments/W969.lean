module
public import W968
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w969P : Nat := 12125773019
def w969H : Nat := w969P^340
def w969N : Nat := 8*w969H
def w969Q : Nat := w969N-1
def w969U : Nat := 13590*(w969Q/5000)
private theorem w969BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w969BasePrime1327 : Nat.Prime 1327 := by norm_num
private theorem w969BasePrime1637 : Nat.Prime 1637 := by norm_num
private theorem w969BasePrime2791 : Nat.Prime 2791 := by norm_num
private theorem w969BasePrime12125773019 : Nat.Prime 12125773019 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(1327,1),(1637,1),(2791,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w969BasePrime2 | exact w969BasePrime1327 | exact w969BasePrime1637 | exact w969BasePrime2791
  · decide +kernel
theorem w969PrimeP : w969P.Prime := w969BasePrime12125773019
theorem w969PrimeQ : w969Q.Prime :=
  companion_pair_pocklington w969P 340 w969Q w969N 3 11394 w969PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w969Window : intervalExcluded (w969Q+1) w969U :=
  prime_power_adjacent_window_both w969Q 0 w969P 339 w969Q w969U 2 21
    w969PrimeQ w969PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w969Complete : intervalExcluded 2 w969U :=
  intervalExcluded_join _ _ _ _ w968Complete w969Window (by decide +kernel)
theorem gap_at_least_three_w969 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w969U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w969Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w969PrimeQ
#print axioms w969Window
#print axioms gap_at_least_three_w969
end Erdos287
