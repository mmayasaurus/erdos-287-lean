module
public import W1024
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1025P : Nat := 282047407
def w1025H : Nat := w1025P^407
def w1025N : Nat := 4*w1025H
def w1025Q : Nat := w1025N+1
def w1025U : Nat := 13590*(w1025N/5000)
private theorem w1025BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1025BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1025BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w1025BasePrime607 : Nat.Prime 607 := by norm_num
private theorem w1025BasePrime1801 : Nat.Prime 1801 := by norm_num
private theorem w1025BasePrime282047407 : Nat.Prime 282047407 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,1),(43,1),(607,1),(1801,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1025BasePrime2 | exact w1025BasePrime3 | exact w1025BasePrime43 | exact w1025BasePrime607 | exact w1025BasePrime1801
  · decide +kernel
theorem w1025PrimeP : w1025P.Prime := w1025BasePrime282047407
theorem w1025PrimeQ : w1025Q.Prime :=
  prime_power_pocklington_fast w1025P 407 w1025Q 2 w1025PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1025Window : intervalExcluded (w1025N+1) w1025U :=
  prime_power_adjacent_window w1025P 406 w1025Q w1025N w1025U 10 2
    w1025PrimeP w1025PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1025Complete : intervalExcluded 2 w1025U :=
  intervalExcluded_join _ _ _ _ w1024Complete w1025Window (by decide +kernel)
theorem gap_at_least_three_w1025 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1025U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1025Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1025PrimeQ
#print axioms w1025Window
#print axioms gap_at_least_three_w1025
end Erdos287
