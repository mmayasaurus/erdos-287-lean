module
public import W1440
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1441P : Nat := 1947397911359
def w1441H : Nat := w1441P^286
def w1441N : Nat := 8*w1441H
def w1441Q : Nat := w1441N-1
def w1441U : Nat := 13590*(w1441Q/5000)
private theorem w1441BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1441BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w1441BasePrime4951 : Nat.Prime 4951 := by norm_num
private theorem w1441BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1441BasePrime77489 : Nat.Prime 77489 := by norm_num
private theorem w1441BasePrime4184407 : Nat.Prime 4184407 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,3),(77489,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1441BasePrime2 | exact w1441BasePrime3 | exact w1441BasePrime77489
  · decide +kernel
private theorem w1441BasePrime1947397911359 : Nat.Prime 1947397911359 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=41) (factorization:=[(2,1),(47,1),(4951,1),(4184407,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1441BasePrime2 | exact w1441BasePrime47 | exact w1441BasePrime4951 | exact w1441BasePrime4184407
  · decide +kernel
theorem w1441PrimeP : w1441P.Prime := w1441BasePrime1947397911359
theorem w1441PrimeQ : w1441Q.Prime :=
  companion_pair_pocklington w1441P 286 w1441Q w1441N 3 11680 w1441PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1441Window : intervalExcluded (w1441Q+1) w1441U :=
  prime_power_adjacent_window_both w1441Q 0 w1441P 285 w1441Q w1441U 2 21
    w1441PrimeQ w1441PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1441Complete : intervalExcluded 2 w1441U :=
  intervalExcluded_join _ _ _ _ w1440Complete w1441Window (by decide +kernel)
theorem gap_at_least_three_w1441 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1441U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1441Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1441PrimeQ
#print axioms w1441Window
#print axioms gap_at_least_three_w1441
end Erdos287
