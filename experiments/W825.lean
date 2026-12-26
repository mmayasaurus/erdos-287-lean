module
public import W824
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w825P : Nat := 7664563
def w825H : Nat := w825P^494
def w825N : Nat := 4*w825H
def w825Q : Nat := w825N+1
def w825U : Nat := 13590*(w825N/5000)
private theorem w825BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w825BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w825BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w825BasePrime73 : Nat.Prime 73 := by norm_num
private theorem w825BasePrime307 : Nat.Prime 307 := by norm_num
private theorem w825BasePrime7664563 : Nat.Prime 7664563 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(19,1),(73,1),(307,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w825BasePrime2 | exact w825BasePrime3 | exact w825BasePrime19 | exact w825BasePrime73 | exact w825BasePrime307
  · decide +kernel
theorem w825PrimeP : w825P.Prime := w825BasePrime7664563
theorem w825PrimeQ : w825Q.Prime :=
  prime_power_pocklington_fast w825P 494 w825Q 2 w825PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w825Window : intervalExcluded (w825N+1) w825U :=
  prime_power_adjacent_window w825P 493 w825Q w825N w825U 10 2
    w825PrimeP w825PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w825Complete : intervalExcluded 2 w825U :=
  intervalExcluded_join _ _ _ _ w824Complete w825Window (by decide +kernel)
theorem gap_at_least_three_w825 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w825U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w825Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w825PrimeQ
#print axioms w825Window
#print axioms gap_at_least_three_w825
end Erdos287
