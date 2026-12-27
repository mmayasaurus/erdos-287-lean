module
public import W976
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w977P : Nat := 510020645219
def w977H : Nat := w977P^293
def w977N : Nat := 8*w977H
def w977Q : Nat := w977N+1
def w977U : Nat := 13590*(w977N/5000)
private theorem w977BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w977BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w977BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w977BasePrime1471 : Nat.Prime 1471 := by norm_num
private theorem w977BasePrime798887 : Nat.Prime 798887 := by norm_num
private theorem w977BasePrime510020645219 : Nat.Prime 510020645219 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(7,1),(31,1),(1471,1),(798887,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w977BasePrime2 | exact w977BasePrime7 | exact w977BasePrime31 | exact w977BasePrime1471 | exact w977BasePrime798887
  · decide +kernel
theorem w977PrimeP : w977P.Prime := w977BasePrime510020645219
theorem w977PrimeQ : w977Q.Prime :=
  prime_power_pocklington_fast w977P 293 w977Q 2 w977PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w977Window : intervalExcluded (w977N+1) w977U :=
  prime_power_adjacent_window w977P 292 w977Q w977N w977U 21 2
    w977PrimeP w977PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w977Complete : intervalExcluded 2 w977U :=
  intervalExcluded_join _ _ _ _ w976Complete w977Window (by decide +kernel)
theorem gap_at_least_three_w977 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w977U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w977Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w977PrimeQ
#print axioms w977Window
#print axioms gap_at_least_three_w977
end Erdos287
