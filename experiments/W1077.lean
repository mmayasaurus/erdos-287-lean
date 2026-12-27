module
public import W1076
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1077P : Nat := 4188559
def w1077H : Nat := w1077P^521
def w1077N : Nat := 4*w1077H
def w1077Q : Nat := w1077N+1
def w1077U : Nat := 13590*(w1077N/5000)
private theorem w1077BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1077BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1077BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1077BasePrime63463 : Nat.Prime 63463 := by norm_num
private theorem w1077BasePrime4188559 : Nat.Prime 4188559 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(11,1),(63463,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1077BasePrime2 | exact w1077BasePrime3 | exact w1077BasePrime11 | exact w1077BasePrime63463
  · decide +kernel
theorem w1077PrimeP : w1077P.Prime := w1077BasePrime4188559
theorem w1077PrimeQ : w1077Q.Prime :=
  prime_power_pocklington_fast w1077P 521 w1077Q 2 w1077PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1077Window : intervalExcluded (w1077N+1) w1077U :=
  prime_power_adjacent_window w1077P 520 w1077Q w1077N w1077U 10 2
    w1077PrimeP w1077PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1077Complete : intervalExcluded 2 w1077U :=
  intervalExcluded_join _ _ _ _ w1076Complete w1077Window (by decide +kernel)
theorem gap_at_least_three_w1077 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1077U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1077Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1077PrimeQ
#print axioms w1077Window
#print axioms gap_at_least_three_w1077
end Erdos287
