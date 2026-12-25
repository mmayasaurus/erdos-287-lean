module
public import W669
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w670P : Nat := 282908767
def w670H : Nat := w670P^399
def w670N : Nat := 4*w670H
def w670Q : Nat := w670N+1
def w670U : Nat := 13590*(w670N/5000)
private theorem w670BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w670BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w670BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w670BasePrime773 : Nat.Prime 773 := by norm_num
private theorem w670BasePrime4357 : Nat.Prime 4357 := by norm_num
private theorem w670BasePrime6735923 : Nat.Prime 6735923 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(773,1),(4357,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w670BasePrime2 | exact w670BasePrime773 | exact w670BasePrime4357
  · decide +kernel
private theorem w670BasePrime282908767 : Nat.Prime 282908767 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(3,1),(7,1),(6735923,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w670BasePrime2 | exact w670BasePrime3 | exact w670BasePrime7 | exact w670BasePrime6735923
  · decide +kernel
theorem w670PrimeP : w670P.Prime := w670BasePrime282908767
theorem w670PrimeQ : w670Q.Prime :=
  prime_power_pocklington_fast w670P 399 w670Q 2 w670PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w670Window : intervalExcluded (w670N+1) w670U :=
  prime_power_adjacent_window w670P 398 w670Q w670N w670U 10 2
    w670PrimeP w670PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w670Complete : intervalExcluded 2 w670U :=
  intervalExcluded_join _ _ _ _ w669Complete w670Window (by decide +kernel)
theorem gap_at_least_three_w670 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w670U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w670Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w670PrimeQ
#print axioms w670Window
#print axioms gap_at_least_three_w670
end Erdos287
