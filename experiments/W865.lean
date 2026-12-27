module
public import W864
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w865P : Nat := 15971413
def w865H : Nat := w865P^473
def w865N : Nat := 6*w865H
def w865Q : Nat := w865N+1
def w865U : Nat := 13590*(w865N/5000)
private theorem w865BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w865BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w865BasePrime331 : Nat.Prime 331 := by norm_num
private theorem w865BasePrime4021 : Nat.Prime 4021 := by norm_num
private theorem w865BasePrime15971413 : Nat.Prime 15971413 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(331,1),(4021,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w865BasePrime2 | exact w865BasePrime3 | exact w865BasePrime331 | exact w865BasePrime4021
  · decide +kernel
theorem w865PrimeP : w865P.Prime := w865BasePrime15971413
theorem w865PrimeQ : w865Q.Prime :=
  prime_power_pocklington_fast w865P 473 w865Q 2 w865PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w865Window : intervalExcluded (w865N+1) w865U :=
  prime_power_adjacent_window w865P 472 w865Q w865N w865U 16 2
    w865PrimeP w865PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w865Complete : intervalExcluded 2 w865U :=
  intervalExcluded_join _ _ _ _ w864Complete w865Window (by decide +kernel)
theorem gap_at_least_three_w865 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w865U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w865Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w865PrimeQ
#print axioms w865Window
#print axioms gap_at_least_three_w865
end Erdos287
