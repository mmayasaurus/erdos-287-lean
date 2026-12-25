module
public import W678
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w679P : Nat := 7677067
def w679H : Nat := w679P^490
def w679N : Nat := 4*w679H
def w679Q : Nat := w679N+1
def w679U : Nat := 13590*(w679N/5000)
private theorem w679BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w679BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w679BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w679BasePrime127951 : Nat.Prime 127951 := by norm_num
private theorem w679BasePrime1279511 : Nat.Prime 1279511 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(5,1),(127951,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w679BasePrime2 | exact w679BasePrime5 | exact w679BasePrime127951
  · decide +kernel
private theorem w679BasePrime7677067 : Nat.Prime 7677067 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(1279511,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w679BasePrime2 | exact w679BasePrime3 | exact w679BasePrime1279511
  · decide +kernel
theorem w679PrimeP : w679P.Prime := w679BasePrime7677067
theorem w679PrimeQ : w679Q.Prime :=
  prime_power_pocklington_fast w679P 490 w679Q 2 w679PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w679Window : intervalExcluded (w679N+1) w679U :=
  prime_power_adjacent_window w679P 489 w679Q w679N w679U 10 2
    w679PrimeP w679PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w679Complete : intervalExcluded 2 w679U :=
  intervalExcluded_join _ _ _ _ w678Complete w679Window (by decide +kernel)
theorem gap_at_least_three_w679 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w679U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w679Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w679PrimeQ
#print axioms w679Window
#print axioms gap_at_least_three_w679
end Erdos287
