module
public import W1231
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1232P : Nat := 10594123849
def w1232H : Nat := w1232P^347
def w1232N : Nat := 4*w1232H
def w1232Q : Nat := w1232N+1
def w1232U : Nat := 13590*(w1232N/5000)
private theorem w1232BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1232BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1232BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1232BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1232BasePrime7583 : Nat.Prime 7583 := by norm_num
private theorem w1232BasePrime1910917 : Nat.Prime 1910917 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(7,1),(7583,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1232BasePrime2 | exact w1232BasePrime3 | exact w1232BasePrime7 | exact w1232BasePrime7583
  · decide +kernel
private theorem w1232BasePrime10594123849 : Nat.Prime 10594123849 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=19) (factorization:=[(2,3),(3,2),(7,1),(11,1),(1910917,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1232BasePrime2 | exact w1232BasePrime3 | exact w1232BasePrime7 | exact w1232BasePrime11 | exact w1232BasePrime1910917
  · decide +kernel
theorem w1232PrimeP : w1232P.Prime := w1232BasePrime10594123849
theorem w1232PrimeQ : w1232Q.Prime :=
  prime_power_pocklington_fast w1232P 347 w1232Q 2 w1232PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1232Window : intervalExcluded (w1232N+1) w1232U :=
  prime_power_adjacent_window w1232P 346 w1232Q w1232N w1232U 10 2
    w1232PrimeP w1232PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1232Complete : intervalExcluded 2 w1232U :=
  intervalExcluded_join _ _ _ _ w1231Complete w1232Window (by decide +kernel)
theorem gap_at_least_three_w1232 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1232U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1232Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1232PrimeQ
#print axioms w1232Window
#print axioms gap_at_least_three_w1232
end Erdos287
