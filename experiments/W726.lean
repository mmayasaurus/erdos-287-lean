module
public import W725
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w726P : Nat := 48464869
def w726H : Nat := w726P^440
def w726N : Nat := 6*w726H
def w726Q : Nat := w726N+1
def w726U : Nat := 13590*(w726N/5000)
private theorem w726BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w726BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w726BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w726BasePrime5563 : Nat.Prime 5563 := by norm_num
private theorem w726BasePrime4038739 : Nat.Prime 4038739 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(11,2),(5563,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w726BasePrime2 | exact w726BasePrime3 | exact w726BasePrime11 | exact w726BasePrime5563
  · decide +kernel
private theorem w726BasePrime48464869 : Nat.Prime 48464869 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,1),(4038739,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w726BasePrime2 | exact w726BasePrime3 | exact w726BasePrime4038739
  · decide +kernel
theorem w726PrimeP : w726P.Prime := w726BasePrime48464869
theorem w726PrimeQ : w726Q.Prime :=
  prime_power_pocklington_fast w726P 440 w726Q 2 w726PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w726Window : intervalExcluded (w726N+1) w726U :=
  prime_power_adjacent_window w726P 439 w726Q w726N w726U 16 2
    w726PrimeP w726PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w726Complete : intervalExcluded 2 w726U :=
  intervalExcluded_join _ _ _ _ w725Complete w726Window (by decide +kernel)
theorem gap_at_least_three_w726 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w726U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w726Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w726PrimeQ
#print axioms w726Window
#print axioms gap_at_least_three_w726
end Erdos287
