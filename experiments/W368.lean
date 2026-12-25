module
public import W367
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w368P : Nat := 305588461
def w368H : Nat := w368P^391
def w368N : Nat := 6*w368H
def w368Q : Nat := w368N+1
def w368U : Nat := 13590*(w368N/5000)
private theorem w368BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w368BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w368BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w368BasePrime53 : Nat.Prime 53 := by norm_num
private theorem w368BasePrime96097 : Nat.Prime 96097 := by norm_num
private theorem w368BasePrime305588461 : Nat.Prime 305588461 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,1),(5,1),(53,1),(96097,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w368BasePrime2 | exact w368BasePrime3 | exact w368BasePrime5 | exact w368BasePrime53 | exact w368BasePrime96097
  · decide +kernel
theorem w368PrimeP : w368P.Prime := w368BasePrime305588461
theorem w368PrimeQ : w368Q.Prime :=
  prime_power_pocklington_fast w368P 391 w368Q 2 w368PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w368Window : intervalExcluded (w368N+1) w368U :=
  prime_power_adjacent_window w368P 390 w368Q w368N w368U 16 2
    w368PrimeP w368PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w368Complete : intervalExcluded 2 w368U :=
  intervalExcluded_join _ _ _ _ w367Complete w368Window (by decide +kernel)
theorem gap_at_least_three_w368 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w368U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w368Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w368PrimeQ
#print axioms w368Window
#print axioms gap_at_least_three_w368
end Erdos287
