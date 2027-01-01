module
public import W1608
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1609P : Nat := 8156557
def w1609H : Nat := w1609P^513
def w1609N : Nat := 6*w1609H
def w1609Q : Nat := w1609N+1
def w1609U : Nat := 13590*(w1609N/5000)
private theorem w1609BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1609BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1609BasePrime226571 : Nat.Prime 226571 := by norm_num
private theorem w1609BasePrime8156557 : Nat.Prime 8156557 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,2),(226571,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1609BasePrime2 | exact w1609BasePrime3 | exact w1609BasePrime226571
  · decide +kernel
theorem w1609PrimeP : w1609P.Prime := w1609BasePrime8156557
theorem w1609PrimeQ : w1609Q.Prime :=
  prime_power_pocklington_fast w1609P 513 w1609Q 2 w1609PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1609Window : intervalExcluded (w1609N+1) w1609U :=
  prime_power_adjacent_window w1609P 512 w1609Q w1609N w1609U 16 2
    w1609PrimeP w1609PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1609Complete : intervalExcluded 2 w1609U :=
  intervalExcluded_join _ _ _ _ w1608Complete w1609Window (by decide +kernel)
theorem gap_at_least_three_w1609 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1609U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1609Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1609PrimeQ
#print axioms w1609Window
#print axioms gap_at_least_three_w1609
end Erdos287
