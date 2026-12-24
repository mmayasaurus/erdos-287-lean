module
public import W273
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w274P : Nat := 1215700644859
def w274H : Nat := w274P^273
def w274N : Nat := 10*w274H
def w274Q : Nat := w274N+1
def w274U : Nat := 13590*(w274N/5000)
private theorem w274BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w274BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w274BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w274BasePrime151 : Nat.Prime 151 := by norm_num
private theorem w274BasePrime3881 : Nat.Prime 3881 := by norm_num
private theorem w274BasePrime3516187 : Nat.Prime 3516187 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(151,1),(3881,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w274BasePrime2 | exact w274BasePrime3 | exact w274BasePrime151 | exact w274BasePrime3881
  · decide +kernel
private theorem w274BasePrime14064749 : Nat.Prime 14064749 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3516187,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w274BasePrime2 | exact w274BasePrime3516187
  · decide +kernel
private theorem w274BasePrime4135036207 : Nat.Prime 4135036207 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(7,2),(14064749,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w274BasePrime2 | exact w274BasePrime3 | exact w274BasePrime7 | exact w274BasePrime14064749
  · decide +kernel
private theorem w274BasePrime1215700644859 : Nat.Prime 1215700644859 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(7,2),(4135036207,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w274BasePrime2 | exact w274BasePrime3 | exact w274BasePrime7 | exact w274BasePrime4135036207
  · decide +kernel
theorem w274PrimeP : w274P.Prime := w274BasePrime1215700644859
theorem w274PrimeQ : w274Q.Prime :=
  prime_power_pocklington_fast w274P 273 w274Q 2 w274PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w274Window : intervalExcluded (w274N+1) w274U :=
  prime_power_adjacent_window w274P 272 w274Q w274N w274U 27 2
    w274PrimeP w274PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w274Complete : intervalExcluded 2 w274U :=
  intervalExcluded_join _ _ _ _ w273Complete w274Window (by decide +kernel)
theorem gap_at_least_three_w274 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w274U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w274Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w274PrimeQ
#print axioms w274Window
#print axioms gap_at_least_three_w274
end Erdos287
