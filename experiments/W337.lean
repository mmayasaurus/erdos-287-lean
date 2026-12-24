module
public import W336
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w337P : Nat := 20474789
def w337H : Nat := w337P^453
def w337N : Nat := 2*w337H
def w337Q : Nat := w337N+1
def w337U : Nat := 13590*(w337N/5000)
private theorem w337BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w337BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w337BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w337BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w337BasePrime281 : Nat.Prime 281 := by norm_num
private theorem w337BasePrime5118697 : Nat.Prime 5118697 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,3),(3,2),(11,1),(23,1),(281,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w337BasePrime2 | exact w337BasePrime3 | exact w337BasePrime11 | exact w337BasePrime23 | exact w337BasePrime281
  · decide +kernel
private theorem w337BasePrime20474789 : Nat.Prime 20474789 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5118697,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w337BasePrime2 | exact w337BasePrime5118697
  · decide +kernel
theorem w337PrimeP : w337P.Prime := w337BasePrime20474789
theorem w337PrimeQ : w337Q.Prime :=
  prime_power_pocklington_fast w337P 453 w337Q 2 w337PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w337Window : intervalExcluded (w337N+1) w337U :=
  prime_power_adjacent_window w337P 452 w337Q w337N w337U 5 2
    w337PrimeP w337PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w337Complete : intervalExcluded 2 w337U :=
  intervalExcluded_join _ _ _ _ w336Complete w337Window (by decide +kernel)
theorem gap_at_least_three_w337 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w337U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w337Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w337PrimeQ
#print axioms w337Window
#print axioms gap_at_least_three_w337
end Erdos287
