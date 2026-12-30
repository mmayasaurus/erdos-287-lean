module
public import W1336
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1337P : Nat := 1242495693787
def w1337H : Nat := w1337P^289
def w1337N : Nat := 10*w1337H
def w1337Q : Nat := w1337N+1
def w1337U : Nat := 13590*(w1337N/5000)
private theorem w1337BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1337BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1337BasePrime192103 : Nat.Prime 192103 := by norm_num
private theorem w1337BasePrime127 : Nat.Prime 127 := by norm_num
private theorem w1337BasePrime1061 : Nat.Prime 1061 := by norm_num
private theorem w1337BasePrime1077977 : Nat.Prime 1077977 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(127,1),(1061,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1337BasePrime2 | exact w1337BasePrime127 | exact w1337BasePrime1061
  · decide +kernel
private theorem w1337BasePrime1242495693787 : Nat.Prime 1242495693787 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(192103,1),(1077977,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1337BasePrime2 | exact w1337BasePrime3 | exact w1337BasePrime192103 | exact w1337BasePrime1077977
  · decide +kernel
theorem w1337PrimeP : w1337P.Prime := w1337BasePrime1242495693787
theorem w1337PrimeQ : w1337Q.Prime :=
  prime_power_pocklington_fast w1337P 289 w1337Q 2 w1337PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1337Window : intervalExcluded (w1337N+1) w1337U :=
  prime_power_adjacent_window w1337P 288 w1337Q w1337N w1337U 27 2
    w1337PrimeP w1337PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1337Complete : intervalExcluded 2 w1337U :=
  intervalExcluded_join _ _ _ _ w1336Complete w1337Window (by decide +kernel)
theorem gap_at_least_three_w1337 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1337U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1337Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1337PrimeQ
#print axioms w1337Window
#print axioms gap_at_least_three_w1337
end Erdos287
