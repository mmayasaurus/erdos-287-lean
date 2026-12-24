module
public import W307
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w308P : Nat := 23936791
def w308H : Nat := w308P^448
def w308N : Nat := 6*w308H
def w308Q : Nat := w308N+1
def w308U : Nat := 13590*(w308N/5000)
private theorem w308BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w308BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w308BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w308BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w308BasePrime113 : Nat.Prime 113 := by norm_num
private theorem w308BasePrime307 : Nat.Prime 307 := by norm_num
private theorem w308BasePrime23936791 : Nat.Prime 23936791 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(3,1),(5,1),(23,1),(113,1),(307,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w308BasePrime2 | exact w308BasePrime3 | exact w308BasePrime5 | exact w308BasePrime23 | exact w308BasePrime113 | exact w308BasePrime307
  · decide +kernel
theorem w308PrimeP : w308P.Prime := w308BasePrime23936791
theorem w308PrimeQ : w308Q.Prime :=
  prime_power_pocklington_fast w308P 448 w308Q 2 w308PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w308Window : intervalExcluded (w308N+1) w308U :=
  prime_power_adjacent_window w308P 447 w308Q w308N w308U 16 2
    w308PrimeP w308PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w308Complete : intervalExcluded 2 w308U :=
  intervalExcluded_join _ _ _ _ w307Complete w308Window (by decide +kernel)
theorem gap_at_least_three_w308 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w308U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w308Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w308PrimeQ
#print axioms w308Window
#print axioms gap_at_least_three_w308
end Erdos287
