module
public import W1441
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1442P : Nat := 905087391623
def w1442H : Nat := w1442P^294
def w1442N : Nat := 4*w1442H
def w1442Q : Nat := w1442N+1
def w1442U : Nat := 13590*(w1442N/5000)
private theorem w1442BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1442BasePrime375359 : Nat.Prime 375359 := by norm_num
private theorem w1442BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1442BasePrime100469 : Nat.Prime 100469 := by norm_num
private theorem w1442BasePrime1205629 : Nat.Prime 1205629 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(100469,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1442BasePrime2 | exact w1442BasePrime3 | exact w1442BasePrime100469
  · decide +kernel
private theorem w1442BasePrime905087391623 : Nat.Prime 905087391623 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(375359,1),(1205629,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1442BasePrime2 | exact w1442BasePrime375359 | exact w1442BasePrime1205629
  · decide +kernel
theorem w1442PrimeP : w1442P.Prime := w1442BasePrime905087391623
theorem w1442PrimeQ : w1442Q.Prime :=
  prime_power_pocklington_fast w1442P 294 w1442Q 2 w1442PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1442Window : intervalExcluded (w1442N+1) w1442U :=
  prime_power_adjacent_window w1442P 293 w1442Q w1442N w1442U 10 2
    w1442PrimeP w1442PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1442Complete : intervalExcluded 2 w1442U :=
  intervalExcluded_join _ _ _ _ w1441Complete w1442Window (by decide +kernel)
theorem gap_at_least_three_w1442 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1442U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1442Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1442PrimeQ
#print axioms w1442Window
#print axioms gap_at_least_three_w1442
end Erdos287
