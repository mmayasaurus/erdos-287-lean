module
public import W1123
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1124P : Nat := 16573763
def w1124H : Nat := w1124P^479
def w1124N : Nat := 6*w1124H
def w1124Q : Nat := w1124N+1
def w1124U : Nat := 13590*(w1124N/5000)
private theorem w1124BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1124BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1124BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1124BasePrime151 : Nat.Prime 151 := by norm_num
private theorem w1124BasePrime8286881 : Nat.Prime 8286881 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,5),(5,1),(7,3),(151,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1124BasePrime2 | exact w1124BasePrime5 | exact w1124BasePrime7 | exact w1124BasePrime151
  · decide +kernel
private theorem w1124BasePrime16573763 : Nat.Prime 16573763 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(8286881,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1124BasePrime2 | exact w1124BasePrime8286881
  · decide +kernel
theorem w1124PrimeP : w1124P.Prime := w1124BasePrime16573763
theorem w1124PrimeQ : w1124Q.Prime :=
  prime_power_pocklington_fast w1124P 479 w1124Q 2 w1124PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1124Window : intervalExcluded (w1124N+1) w1124U :=
  prime_power_adjacent_window w1124P 478 w1124Q w1124N w1124U 16 2
    w1124PrimeP w1124PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1124Complete : intervalExcluded 2 w1124U :=
  intervalExcluded_join _ _ _ _ w1123Complete w1124Window (by decide +kernel)
theorem gap_at_least_three_w1124 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1124U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1124Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1124PrimeQ
#print axioms w1124Window
#print axioms gap_at_least_three_w1124
end Erdos287
