module
public import W982
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w983P : Nat := 1580951569
def w983H : Nat := w983P^373
def w983N : Nat := 4*w983H
def w983Q : Nat := w983N+1
def w983U : Nat := 13590*(w983N/5000)
private theorem w983BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w983BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w983BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w983BasePrime739 : Nat.Prime 739 := by norm_num
private theorem w983BasePrime6367 : Nat.Prime 6367 := by norm_num
private theorem w983BasePrime1580951569 : Nat.Prime 1580951569 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,4),(3,1),(7,1),(739,1),(6367,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w983BasePrime2 | exact w983BasePrime3 | exact w983BasePrime7 | exact w983BasePrime739 | exact w983BasePrime6367
  · decide +kernel
theorem w983PrimeP : w983P.Prime := w983BasePrime1580951569
theorem w983PrimeQ : w983Q.Prime :=
  prime_power_pocklington_fast w983P 373 w983Q 2 w983PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w983Window : intervalExcluded (w983N+1) w983U :=
  prime_power_adjacent_window w983P 372 w983Q w983N w983U 10 2
    w983PrimeP w983PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w983Complete : intervalExcluded 2 w983U :=
  intervalExcluded_join _ _ _ _ w982Complete w983Window (by decide +kernel)
theorem gap_at_least_three_w983 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w983U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w983Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w983PrimeQ
#print axioms w983Window
#print axioms gap_at_least_three_w983
end Erdos287
