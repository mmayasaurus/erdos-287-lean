module
public import W699
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w700P : Nat := 646978271503
def w700H : Nat := w700P^286
def w700N : Nat := 6*w700H
def w700Q : Nat := w700N-1
def w700U : Nat := 13590*(w700Q/5000)
private theorem w700BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w700BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w700BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w700BasePrime47269 : Nat.Prime 47269 := by norm_num
private theorem w700BasePrime53051 : Nat.Prime 53051 := by norm_num
private theorem w700BasePrime646978271503 : Nat.Prime 646978271503 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(43,1),(47269,1),(53051,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w700BasePrime2 | exact w700BasePrime3 | exact w700BasePrime43 | exact w700BasePrime47269 | exact w700BasePrime53051
  · decide +kernel
theorem w700PrimeP : w700P.Prime := w700BasePrime646978271503
theorem w700PrimeQ : w700Q.Prime :=
  companion_pair_pocklington w700P 286 w700Q w700N 3 11225 w700PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w700Window : intervalExcluded (w700Q+1) w700U :=
  prime_power_adjacent_window_both w700Q 0 w700P 285 w700Q w700U 2 16
    w700PrimeQ w700PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w700Complete : intervalExcluded 2 w700U :=
  intervalExcluded_join _ _ _ _ w699Complete w700Window (by decide +kernel)
theorem gap_at_least_three_w700 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w700U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w700Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w700PrimeQ
#print axioms w700Window
#print axioms gap_at_least_three_w700
end Erdos287
