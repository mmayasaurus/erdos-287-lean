module
public import W713
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w714P : Nat := 25078606187
def w714H : Nat := w714P^325
def w714N : Nat := 8*w714H
def w714Q : Nat := w714N+1
def w714U : Nat := 13590*(w714N/5000)
private theorem w714BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w714BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w714BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w714BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w714BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w714BasePrime27043 : Nat.Prime 27043 := by norm_num
private theorem w714BasePrime2596129 : Nat.Prime 2596129 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,5),(3,1),(27043,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w714BasePrime2 | exact w714BasePrime3 | exact w714BasePrime27043
  · decide +kernel
private theorem w714BasePrime545187091 : Nat.Prime 545187091 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(3,1),(5,1),(7,1),(2596129,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w714BasePrime2 | exact w714BasePrime3 | exact w714BasePrime5 | exact w714BasePrime7 | exact w714BasePrime2596129
  · decide +kernel
private theorem w714BasePrime25078606187 : Nat.Prime 25078606187 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(23,1),(545187091,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w714BasePrime2 | exact w714BasePrime23 | exact w714BasePrime545187091
  · decide +kernel
theorem w714PrimeP : w714P.Prime := w714BasePrime25078606187
theorem w714PrimeQ : w714Q.Prime :=
  prime_power_pocklington_fast w714P 325 w714Q 2 w714PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w714Window : intervalExcluded (w714N+1) w714U :=
  prime_power_adjacent_window w714P 324 w714Q w714N w714U 21 2
    w714PrimeP w714PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w714Complete : intervalExcluded 2 w714U :=
  intervalExcluded_join _ _ _ _ w713Complete w714Window (by decide +kernel)
theorem gap_at_least_three_w714 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w714U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w714Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w714PrimeQ
#print axioms w714Window
#print axioms gap_at_least_three_w714
end Erdos287
