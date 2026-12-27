module
public import W996
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w997P : Nat := 1944737
def w997H : Nat := w997P^546
def w997N : Nat := 4*w997H
def w997Q : Nat := w997N+1
def w997U : Nat := 13590*(w997N/5000)
private theorem w997BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w997BasePrime60773 : Nat.Prime 60773 := by norm_num
private theorem w997BasePrime1944737 : Nat.Prime 1944737 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,5),(60773,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w997BasePrime2 | exact w997BasePrime60773
  · decide +kernel
theorem w997PrimeP : w997P.Prime := w997BasePrime1944737
theorem w997PrimeQ : w997Q.Prime :=
  prime_power_pocklington_fast w997P 546 w997Q 2 w997PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w997Window : intervalExcluded (w997N+1) w997U :=
  prime_power_adjacent_window w997P 545 w997Q w997N w997U 10 2
    w997PrimeP w997PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w997Complete : intervalExcluded 2 w997U :=
  intervalExcluded_join _ _ _ _ w996Complete w997Window (by decide +kernel)
theorem gap_at_least_three_w997 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w997U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w997Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w997PrimeQ
#print axioms w997Window
#print axioms gap_at_least_three_w997
end Erdos287
