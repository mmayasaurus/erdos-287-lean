module
public import W919
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w920P : Nat := 44867134699
def w920H : Nat := w920P^321
def w920N : Nat := 4*w920H
def w920Q : Nat := w920N+1
def w920U : Nat := 13590*(w920N/5000)
private theorem w920BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w920BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w920BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w920BasePrime1103 : Nat.Prime 1103 := by norm_num
private theorem w920BasePrime356819 : Nat.Prime 356819 := by norm_num
private theorem w920BasePrime44867134699 : Nat.Prime 44867134699 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(19,1),(1103,1),(356819,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w920BasePrime2 | exact w920BasePrime3 | exact w920BasePrime19 | exact w920BasePrime1103 | exact w920BasePrime356819
  · decide +kernel
theorem w920PrimeP : w920P.Prime := w920BasePrime44867134699
theorem w920PrimeQ : w920Q.Prime :=
  prime_power_pocklington_fast w920P 321 w920Q 2 w920PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w920Window : intervalExcluded (w920N+1) w920U :=
  prime_power_adjacent_window w920P 320 w920Q w920N w920U 10 2
    w920PrimeP w920PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w920Complete : intervalExcluded 2 w920U :=
  intervalExcluded_join _ _ _ _ w919Complete w920Window (by decide +kernel)
theorem gap_at_least_three_w920 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w920U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w920Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w920PrimeQ
#print axioms w920Window
#print axioms gap_at_least_three_w920
end Erdos287
