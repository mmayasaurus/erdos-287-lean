module
public import W1585
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1586P : Nat := 32187817339
def w1586H : Nat := w1586P^337
def w1586N : Nat := 4*w1586H
def w1586Q : Nat := w1586N+1
def w1586U : Nat := 13590*(w1586N/5000)
private theorem w1586BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1586BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1586BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1586BasePrime45613 : Nat.Prime 45613 := by norm_num
private theorem w1586BasePrime81282367 : Nat.Prime 81282367 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,4),(11,1),(45613,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1586BasePrime2 | exact w1586BasePrime3 | exact w1586BasePrime11 | exact w1586BasePrime45613
  · decide +kernel
private theorem w1586BasePrime5364636223 : Nat.Prime 5364636223 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(11,1),(81282367,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1586BasePrime2 | exact w1586BasePrime3 | exact w1586BasePrime11 | exact w1586BasePrime81282367
  · decide +kernel
private theorem w1586BasePrime32187817339 : Nat.Prime 32187817339 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(5364636223,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1586BasePrime2 | exact w1586BasePrime3 | exact w1586BasePrime5364636223
  · decide +kernel
theorem w1586PrimeP : w1586P.Prime := w1586BasePrime32187817339
theorem w1586PrimeQ : w1586Q.Prime :=
  prime_power_pocklington_fast w1586P 337 w1586Q 2 w1586PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1586Window : intervalExcluded (w1586N+1) w1586U :=
  prime_power_adjacent_window w1586P 336 w1586Q w1586N w1586U 10 2
    w1586PrimeP w1586PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1586Complete : intervalExcluded 2 w1586U :=
  intervalExcluded_join _ _ _ _ w1585Complete w1586Window (by decide +kernel)
theorem gap_at_least_three_w1586 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1586U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1586Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1586PrimeQ
#print axioms w1586Window
#print axioms gap_at_least_three_w1586
end Erdos287
