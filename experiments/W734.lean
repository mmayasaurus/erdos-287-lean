module
public import W733
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w734P : Nat := 6021571
def w734H : Nat := w734P^499
def w734N : Nat := 6*w734H
def w734Q : Nat := w734N+1
def w734U : Nat := 13590*(w734N/5000)
private theorem w734BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w734BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w734BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w734BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w734BasePrime11807 : Nat.Prime 11807 := by norm_num
private theorem w734BasePrime6021571 : Nat.Prime 6021571 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(5,1),(17,1),(11807,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w734BasePrime2 | exact w734BasePrime3 | exact w734BasePrime5 | exact w734BasePrime17 | exact w734BasePrime11807
  · decide +kernel
theorem w734PrimeP : w734P.Prime := w734BasePrime6021571
theorem w734PrimeQ : w734Q.Prime :=
  prime_power_pocklington_fast w734P 499 w734Q 2 w734PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w734Window : intervalExcluded (w734N+1) w734U :=
  prime_power_adjacent_window w734P 498 w734Q w734N w734U 16 2
    w734PrimeP w734PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w734Complete : intervalExcluded 2 w734U :=
  intervalExcluded_join _ _ _ _ w733Complete w734Window (by decide +kernel)
theorem gap_at_least_three_w734 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w734U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w734Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w734PrimeQ
#print axioms w734Window
#print axioms gap_at_least_three_w734
end Erdos287
