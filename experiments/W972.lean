module
public import W971
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w972P : Nat := 201111641
def w972H : Nat := w972P^413
def w972N : Nat := 6*w972H
def w972Q : Nat := w972N+1
def w972U : Nat := 13590*(w972N/5000)
private theorem w972BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w972BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w972BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w972BasePrime167593 : Nat.Prime 167593 := by norm_num
private theorem w972BasePrime5027791 : Nat.Prime 5027791 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(5,1),(167593,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w972BasePrime2 | exact w972BasePrime3 | exact w972BasePrime5 | exact w972BasePrime167593
  · decide +kernel
private theorem w972BasePrime201111641 : Nat.Prime 201111641 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(5,1),(5027791,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w972BasePrime2 | exact w972BasePrime5 | exact w972BasePrime5027791
  · decide +kernel
theorem w972PrimeP : w972P.Prime := w972BasePrime201111641
theorem w972PrimeQ : w972Q.Prime :=
  prime_power_pocklington_fast w972P 413 w972Q 2 w972PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w972Window : intervalExcluded (w972N+1) w972U :=
  prime_power_adjacent_window w972P 412 w972Q w972N w972U 16 2
    w972PrimeP w972PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w972Complete : intervalExcluded 2 w972U :=
  intervalExcluded_join _ _ _ _ w971Complete w972Window (by decide +kernel)
theorem gap_at_least_three_w972 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w972U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w972Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w972PrimeQ
#print axioms w972Window
#print axioms gap_at_least_three_w972
end Erdos287
