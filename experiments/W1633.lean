module
public import W1632
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1633P : Nat := 5023150357
def w1633H : Nat := w1633P^366
def w1633N : Nat := 4*w1633H
def w1633Q : Nat := w1633N+1
def w1633U : Nat := 13590*(w1633N/5000)
private theorem w1633BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1633BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1633BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1633BasePrime883 : Nat.Prime 883 := by norm_num
private theorem w1633BasePrime67723 : Nat.Prime 67723 := by norm_num
private theorem w1633BasePrime5023150357 : Nat.Prime 5023150357 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,2),(3,1),(7,1),(883,1),(67723,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1633BasePrime2 | exact w1633BasePrime3 | exact w1633BasePrime7 | exact w1633BasePrime883 | exact w1633BasePrime67723
  · decide +kernel
theorem w1633PrimeP : w1633P.Prime := w1633BasePrime5023150357
theorem w1633PrimeQ : w1633Q.Prime :=
  prime_power_pocklington_fast w1633P 366 w1633Q 2 w1633PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1633Window : intervalExcluded (w1633N+1) w1633U :=
  prime_power_adjacent_window w1633P 365 w1633Q w1633N w1633U 10 2
    w1633PrimeP w1633PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1633Complete : intervalExcluded 2 w1633U :=
  intervalExcluded_join _ _ _ _ w1632Complete w1633Window (by decide +kernel)
theorem gap_at_least_three_w1633 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1633U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1633Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1633PrimeQ
#print axioms w1633Window
#print axioms gap_at_least_three_w1633
end Erdos287
