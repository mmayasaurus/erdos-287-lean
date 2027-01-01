module
public import W1641
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1642P : Nat := 15028421411
def w1642H : Nat := w1642P^349
def w1642N : Nat := 6*w1642H
def w1642Q : Nat := w1642N+1
def w1642U : Nat := 13590*(w1642N/5000)
private theorem w1642BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1642BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1642BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1642BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1642BasePrime223 : Nat.Prime 223 := by norm_num
private theorem w1642BasePrime2783041 : Nat.Prime 2783041 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=17) (factorization:=[(2,6),(3,1),(5,1),(13,1),(223,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1642BasePrime2 | exact w1642BasePrime3 | exact w1642BasePrime5 | exact w1642BasePrime13 | exact w1642BasePrime223
  · decide +kernel
private theorem w1642BasePrime1502842141 : Nat.Prime 1502842141 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,3),(5,1),(2783041,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1642BasePrime2 | exact w1642BasePrime3 | exact w1642BasePrime5 | exact w1642BasePrime2783041
  · decide +kernel
private theorem w1642BasePrime15028421411 : Nat.Prime 15028421411 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(1502842141,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1642BasePrime2 | exact w1642BasePrime5 | exact w1642BasePrime1502842141
  · decide +kernel
theorem w1642PrimeP : w1642P.Prime := w1642BasePrime15028421411
theorem w1642PrimeQ : w1642Q.Prime :=
  prime_power_pocklington_fast w1642P 349 w1642Q 2 w1642PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1642Window : intervalExcluded (w1642N+1) w1642U :=
  prime_power_adjacent_window w1642P 348 w1642Q w1642N w1642U 16 2
    w1642PrimeP w1642PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1642Complete : intervalExcluded 2 w1642U :=
  intervalExcluded_join _ _ _ _ w1641Complete w1642Window (by decide +kernel)
theorem gap_at_least_three_w1642 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1642U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1642Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1642PrimeQ
#print axioms w1642Window
#print axioms gap_at_least_three_w1642
end Erdos287
