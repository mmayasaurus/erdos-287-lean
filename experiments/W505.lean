module
public import W504
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w505P : Nat := 1337212727
def w505H : Nat := w505P^366
def w505N : Nat := 4*w505H
def w505Q : Nat := w505N+1
def w505U : Nat := 13590*(w505N/5000)
private theorem w505BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w505BasePrime3461 : Nat.Prime 3461 := by norm_num
private theorem w505BasePrime193183 : Nat.Prime 193183 := by norm_num
private theorem w505BasePrime1337212727 : Nat.Prime 1337212727 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3461,1),(193183,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w505BasePrime2 | exact w505BasePrime3461 | exact w505BasePrime193183
  · decide +kernel
theorem w505PrimeP : w505P.Prime := w505BasePrime1337212727
theorem w505PrimeQ : w505Q.Prime :=
  prime_power_pocklington_fast w505P 366 w505Q 2 w505PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w505Window : intervalExcluded (w505N+1) w505U :=
  prime_power_adjacent_window w505P 365 w505Q w505N w505U 10 2
    w505PrimeP w505PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w505Complete : intervalExcluded 2 w505U :=
  intervalExcluded_join _ _ _ _ w504Complete w505Window (by decide +kernel)
theorem gap_at_least_three_w505 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w505U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w505Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w505PrimeQ
#print axioms w505Window
#print axioms gap_at_least_three_w505
end Erdos287
