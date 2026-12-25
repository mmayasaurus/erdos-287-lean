module
public import W453
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w454P : Nat := 4218173
def w454H : Nat := w454P^503
def w454N : Nat := 4*w454H
def w454Q : Nat := w454N-1
def w454U : Nat := 13590*(w454Q/5000)
private theorem w454BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w454BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w454BasePrime150649 : Nat.Prime 150649 := by norm_num
private theorem w454BasePrime4218173 : Nat.Prime 4218173 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(7,1),(150649,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w454BasePrime2 | exact w454BasePrime7 | exact w454BasePrime150649
  · decide +kernel
theorem w454PrimeP : w454P.Prime := w454BasePrime4218173
theorem w454PrimeQ : w454Q.Prime :=
  companion_pair_pocklington w454P 503 w454Q w454N 3 11074 w454PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w454Window : intervalExcluded (w454Q+1) w454U :=
  prime_power_adjacent_window_both w454Q 0 w454P 502 w454Q w454U 2 10
    w454PrimeQ w454PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w454Complete : intervalExcluded 2 w454U :=
  intervalExcluded_join _ _ _ _ w453Complete w454Window (by decide +kernel)
theorem gap_at_least_three_w454 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w454U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w454Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w454PrimeQ
#print axioms w454Window
#print axioms gap_at_least_three_w454
end Erdos287
