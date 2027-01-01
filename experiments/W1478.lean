module
public import W1477
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1478P : Nat := 246132954709
def w1478H : Nat := w1478P^309
def w1478N : Nat := 4*w1478H
def w1478Q : Nat := w1478N+1
def w1478U : Nat := 13590*(w1478N/5000)
private theorem w1478BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1478BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1478BasePrime860689 : Nat.Prime 860689 := by norm_num
private theorem w1478BasePrime23831 : Nat.Prime 23831 := by norm_num
private theorem w1478BasePrime246132954709 : Nat.Prime 246132954709 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,1),(860689,1),(23831,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1478BasePrime2 | exact w1478BasePrime3 | exact w1478BasePrime860689 | exact w1478BasePrime23831
  · decide +kernel
theorem w1478PrimeP : w1478P.Prime := w1478BasePrime246132954709
theorem w1478PrimeQ : w1478Q.Prime :=
  prime_power_pocklington_fast w1478P 309 w1478Q 2 w1478PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1478Window : intervalExcluded (w1478N+1) w1478U :=
  prime_power_adjacent_window w1478P 308 w1478Q w1478N w1478U 10 2
    w1478PrimeP w1478PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1478Complete : intervalExcluded 2 w1478U :=
  intervalExcluded_join _ _ _ _ w1477Complete w1478Window (by decide +kernel)
theorem gap_at_least_three_w1478 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1478U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1478Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1478PrimeQ
#print axioms w1478Window
#print axioms gap_at_least_three_w1478
end Erdos287
