module
public import W811
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w812P : Nat := 917548958387
def w812H : Nat := w812P^284
def w812N : Nat := 10*w812H
def w812Q : Nat := w812N+1
def w812U : Nat := 13590*(w812N/5000)
private theorem w812BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w812BasePrime71 : Nat.Prime 71 := by norm_num
private theorem w812BasePrime2663 : Nat.Prime 2663 := by norm_num
private theorem w812BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w812BasePrime60661 : Nat.Prime 60661 := by norm_num
private theorem w812BasePrime2426441 : Nat.Prime 2426441 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(5,1),(60661,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w812BasePrime2 | exact w812BasePrime5 | exact w812BasePrime60661
  · decide +kernel
private theorem w812BasePrime917548958387 : Nat.Prime 917548958387 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(71,1),(2663,1),(2426441,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w812BasePrime2 | exact w812BasePrime71 | exact w812BasePrime2663 | exact w812BasePrime2426441
  · decide +kernel
theorem w812PrimeP : w812P.Prime := w812BasePrime917548958387
theorem w812PrimeQ : w812Q.Prime :=
  prime_power_pocklington_fast w812P 284 w812Q 2 w812PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w812Window : intervalExcluded (w812N+1) w812U :=
  prime_power_adjacent_window w812P 283 w812Q w812N w812U 27 2
    w812PrimeP w812PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w812Complete : intervalExcluded 2 w812U :=
  intervalExcluded_join _ _ _ _ w811Complete w812Window (by decide +kernel)
theorem gap_at_least_three_w812 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w812U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w812Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w812PrimeQ
#print axioms w812Window
#print axioms gap_at_least_three_w812
end Erdos287
