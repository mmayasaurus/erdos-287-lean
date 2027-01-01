module
public import W1590
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1591P : Nat := 925090721
def w1591H : Nat := w1591P^395
def w1591N : Nat := 8*w1591H
def w1591Q : Nat := w1591N+1
def w1591U : Nat := 13590*(w1591N/5000)
private theorem w1591BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1591BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1591BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1591BasePrime199373 : Nat.Prime 199373 := by norm_num
private theorem w1591BasePrime925090721 : Nat.Prime 925090721 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,5),(5,1),(29,1),(199373,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1591BasePrime2 | exact w1591BasePrime5 | exact w1591BasePrime29 | exact w1591BasePrime199373
  · decide +kernel
theorem w1591PrimeP : w1591P.Prime := w1591BasePrime925090721
theorem w1591PrimeQ : w1591Q.Prime :=
  prime_power_pocklington_fast w1591P 395 w1591Q 2 w1591PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1591Window : intervalExcluded (w1591N+1) w1591U :=
  prime_power_adjacent_window w1591P 394 w1591Q w1591N w1591U 21 2
    w1591PrimeP w1591PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1591Complete : intervalExcluded 2 w1591U :=
  intervalExcluded_join _ _ _ _ w1590Complete w1591Window (by decide +kernel)
theorem gap_at_least_three_w1591 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1591U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1591Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1591PrimeQ
#print axioms w1591Window
#print axioms gap_at_least_three_w1591
end Erdos287
