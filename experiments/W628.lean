module
public import W627
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w628P : Nat := 2335091981
def w628H : Nat := w628P^359
def w628N : Nat := 6*w628H
def w628Q : Nat := w628N+1
def w628U : Nat := 13590*(w628N/5000)
private theorem w628BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w628BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w628BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w628BasePrime101 : Nat.Prime 101 := by norm_num
private theorem w628BasePrime173 : Nat.Prime 173 := by norm_num
private theorem w628BasePrime257 : Nat.Prime 257 := by norm_num
private theorem w628BasePrime8981123 : Nat.Prime 8981123 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(101,1),(173,1),(257,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w628BasePrime2 | exact w628BasePrime101 | exact w628BasePrime173 | exact w628BasePrime257
  · decide +kernel
private theorem w628BasePrime2335091981 : Nat.Prime 2335091981 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(13,1),(8981123,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w628BasePrime2 | exact w628BasePrime5 | exact w628BasePrime13 | exact w628BasePrime8981123
  · decide +kernel
theorem w628PrimeP : w628P.Prime := w628BasePrime2335091981
theorem w628PrimeQ : w628Q.Prime :=
  prime_power_pocklington_fast w628P 359 w628Q 2 w628PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w628Window : intervalExcluded (w628N+1) w628U :=
  prime_power_adjacent_window w628P 358 w628Q w628N w628U 16 2
    w628PrimeP w628PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w628Complete : intervalExcluded 2 w628U :=
  intervalExcluded_join _ _ _ _ w627Complete w628Window (by decide +kernel)
theorem gap_at_least_three_w628 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w628U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w628Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w628PrimeQ
#print axioms w628Window
#print axioms gap_at_least_three_w628
end Erdos287
