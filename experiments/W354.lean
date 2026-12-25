module
public import W353
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w354P : Nat := 8925419
def w354H : Nat := w354P^477
def w354N : Nat := 2*w354H
def w354Q : Nat := w354N+1
def w354U : Nat := 13590*(w354N/5000)
private theorem w354BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w354BasePrime73 : Nat.Prime 73 := by norm_num
private theorem w354BasePrime113 : Nat.Prime 113 := by norm_num
private theorem w354BasePrime541 : Nat.Prime 541 := by norm_num
private theorem w354BasePrime8925419 : Nat.Prime 8925419 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(73,1),(113,1),(541,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w354BasePrime2 | exact w354BasePrime73 | exact w354BasePrime113 | exact w354BasePrime541
  · decide +kernel
theorem w354PrimeP : w354P.Prime := w354BasePrime8925419
theorem w354PrimeQ : w354Q.Prime :=
  prime_power_pocklington_fast w354P 477 w354Q 2 w354PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w354Window : intervalExcluded (w354N+1) w354U :=
  prime_power_adjacent_window w354P 476 w354Q w354N w354U 5 2
    w354PrimeP w354PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w354Complete : intervalExcluded 2 w354U :=
  intervalExcluded_join _ _ _ _ w353Complete w354Window (by decide +kernel)
theorem gap_at_least_three_w354 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w354U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w354Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w354PrimeQ
#print axioms w354Window
#print axioms gap_at_least_three_w354
end Erdos287
