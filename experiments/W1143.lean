module
public import W1142
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1143P : Nat := 31095931673
def w1143H : Nat := w1143P^330
def w1143N : Nat := 4*w1143H
def w1143Q : Nat := w1143N+1
def w1143U : Nat := 13590*(w1143N/5000)
private theorem w1143BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1143BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1143BasePrime149 : Nat.Prime 149 := by norm_num
private theorem w1143BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1143BasePrime1979 : Nat.Prime 1979 := by norm_num
private theorem w1143BasePrime2006707 : Nat.Prime 2006707 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(13,2),(1979,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1143BasePrime2 | exact w1143BasePrime3 | exact w1143BasePrime13 | exact w1143BasePrime1979
  · decide +kernel
private theorem w1143BasePrime31095931673 : Nat.Prime 31095931673 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(13,1),(149,1),(2006707,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1143BasePrime2 | exact w1143BasePrime13 | exact w1143BasePrime149 | exact w1143BasePrime2006707
  · decide +kernel
theorem w1143PrimeP : w1143P.Prime := w1143BasePrime31095931673
theorem w1143PrimeQ : w1143Q.Prime :=
  prime_power_pocklington_fast w1143P 330 w1143Q 2 w1143PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1143Window : intervalExcluded (w1143N+1) w1143U :=
  prime_power_adjacent_window w1143P 329 w1143Q w1143N w1143U 10 2
    w1143PrimeP w1143PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1143Complete : intervalExcluded 2 w1143U :=
  intervalExcluded_join _ _ _ _ w1142Complete w1143Window (by decide +kernel)
theorem gap_at_least_three_w1143 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1143U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1143Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1143PrimeQ
#print axioms w1143Window
#print axioms gap_at_least_three_w1143
end Erdos287
