module
public import W1668
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1669P : Nat := 30932711
def w1669H : Nat := w1669P^475
def w1669N : Nat := 2*w1669H
def w1669Q : Nat := w1669N+1
def w1669U : Nat := 13590*(w1669N/5000)
private theorem w1669BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1669BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1669BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1669BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1669BasePrime4483 : Nat.Prime 4483 := by norm_num
private theorem w1669BasePrime3093271 : Nat.Prime 3093271 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(3,1),(5,1),(23,1),(4483,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1669BasePrime2 | exact w1669BasePrime3 | exact w1669BasePrime5 | exact w1669BasePrime23 | exact w1669BasePrime4483
  · decide +kernel
private theorem w1669BasePrime30932711 : Nat.Prime 30932711 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=37) (factorization:=[(2,1),(5,1),(3093271,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1669BasePrime2 | exact w1669BasePrime5 | exact w1669BasePrime3093271
  · decide +kernel
theorem w1669PrimeP : w1669P.Prime := w1669BasePrime30932711
theorem w1669PrimeQ : w1669Q.Prime :=
  prime_power_pocklington_fast w1669P 475 w1669Q 2 w1669PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1669Window : intervalExcluded (w1669N+1) w1669U :=
  prime_power_adjacent_window w1669P 474 w1669Q w1669N w1669U 5 2
    w1669PrimeP w1669PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1669Complete : intervalExcluded 2 w1669U :=
  intervalExcluded_join _ _ _ _ w1668Complete w1669Window (by decide +kernel)
theorem gap_at_least_three_w1669 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1669U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1669Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1669PrimeQ
#print axioms w1669Window
#print axioms gap_at_least_three_w1669
end Erdos287
