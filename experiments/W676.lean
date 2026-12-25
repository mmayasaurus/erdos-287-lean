module
public import W675
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w676P : Nat := 10270693
def w676H : Nat := w676P^481
def w676N : Nat := 6*w676H
def w676Q : Nat := w676N+1
def w676U : Nat := 13590*(w676N/5000)
private theorem w676BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w676BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w676BasePrime61 : Nat.Prime 61 := by norm_num
private theorem w676BasePrime1559 : Nat.Prime 1559 := by norm_num
private theorem w676BasePrime10270693 : Nat.Prime 10270693 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,3),(61,1),(1559,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w676BasePrime2 | exact w676BasePrime3 | exact w676BasePrime61 | exact w676BasePrime1559
  · decide +kernel
theorem w676PrimeP : w676P.Prime := w676BasePrime10270693
theorem w676PrimeQ : w676Q.Prime :=
  prime_power_pocklington_fast w676P 481 w676Q 2 w676PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w676Window : intervalExcluded (w676N+1) w676U :=
  prime_power_adjacent_window w676P 480 w676Q w676N w676U 16 2
    w676PrimeP w676PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w676Complete : intervalExcluded 2 w676U :=
  intervalExcluded_join _ _ _ _ w675Complete w676Window (by decide +kernel)
theorem gap_at_least_three_w676 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w676U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w676Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w676PrimeQ
#print axioms w676Window
#print axioms gap_at_least_three_w676
end Erdos287
