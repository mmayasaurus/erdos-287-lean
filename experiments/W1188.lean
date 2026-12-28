module
public import W1187
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1188P : Nat := 80580421
def w1188H : Nat := w1188P^439
def w1188N : Nat := 6*w1188H
def w1188Q : Nat := w1188N+1
def w1188U : Nat := 13590*(w1188N/5000)
private theorem w1188BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1188BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1188BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1188BasePrime49741 : Nat.Prime 49741 := by norm_num
private theorem w1188BasePrime80580421 : Nat.Prime 80580421 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,4),(5,1),(49741,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1188BasePrime2 | exact w1188BasePrime3 | exact w1188BasePrime5 | exact w1188BasePrime49741
  · decide +kernel
theorem w1188PrimeP : w1188P.Prime := w1188BasePrime80580421
theorem w1188PrimeQ : w1188Q.Prime :=
  prime_power_pocklington_fast w1188P 439 w1188Q 2 w1188PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1188Window : intervalExcluded (w1188N+1) w1188U :=
  prime_power_adjacent_window w1188P 438 w1188Q w1188N w1188U 16 2
    w1188PrimeP w1188PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1188Complete : intervalExcluded 2 w1188U :=
  intervalExcluded_join _ _ _ _ w1187Complete w1188Window (by decide +kernel)
theorem gap_at_least_three_w1188 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1188U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1188Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1188PrimeQ
#print axioms w1188Window
#print axioms gap_at_least_three_w1188
end Erdos287
