module
public import W688
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w689P : Nat := 2613397
def w689H : Nat := w689P^526
def w689N : Nat := 4*w689H
def w689Q : Nat := w689N+1
def w689U : Nat := 13590*(w689N/5000)
private theorem w689BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w689BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w689BasePrime89 : Nat.Prime 89 := by norm_num
private theorem w689BasePrime2447 : Nat.Prime 2447 := by norm_num
private theorem w689BasePrime2613397 : Nat.Prime 2613397 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(89,1),(2447,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w689BasePrime2 | exact w689BasePrime3 | exact w689BasePrime89 | exact w689BasePrime2447
  · decide +kernel
theorem w689PrimeP : w689P.Prime := w689BasePrime2613397
theorem w689PrimeQ : w689Q.Prime :=
  prime_power_pocklington_fast w689P 526 w689Q 2 w689PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w689Window : intervalExcluded (w689N+1) w689U :=
  prime_power_adjacent_window w689P 525 w689Q w689N w689U 10 2
    w689PrimeP w689PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w689Complete : intervalExcluded 2 w689U :=
  intervalExcluded_join _ _ _ _ w688Complete w689Window (by decide +kernel)
theorem gap_at_least_three_w689 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w689U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w689Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w689PrimeQ
#print axioms w689Window
#print axioms gap_at_least_three_w689
end Erdos287
