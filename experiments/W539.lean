module
public import W538
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w539P : Nat := 167311097
def w539H : Nat := w539P^407
def w539N : Nat := 6*w539H
def w539Q : Nat := w539N+1
def w539U : Nat := 13590*(w539N/5000)
private theorem w539BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w539BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w539BasePrime213407 : Nat.Prime 213407 := by norm_num
private theorem w539BasePrime20913887 : Nat.Prime 20913887 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(7,2),(213407,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w539BasePrime2 | exact w539BasePrime7 | exact w539BasePrime213407
  · decide +kernel
private theorem w539BasePrime167311097 : Nat.Prime 167311097 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(20913887,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w539BasePrime2 | exact w539BasePrime20913887
  · decide +kernel
theorem w539PrimeP : w539P.Prime := w539BasePrime167311097
theorem w539PrimeQ : w539Q.Prime :=
  prime_power_pocklington_fast w539P 407 w539Q 2 w539PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w539Window : intervalExcluded (w539N+1) w539U :=
  prime_power_adjacent_window w539P 406 w539Q w539N w539U 16 2
    w539PrimeP w539PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w539Complete : intervalExcluded 2 w539U :=
  intervalExcluded_join _ _ _ _ w538Complete w539Window (by decide +kernel)
theorem gap_at_least_three_w539 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w539U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w539Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w539PrimeQ
#print axioms w539Window
#print axioms gap_at_least_three_w539
end Erdos287
