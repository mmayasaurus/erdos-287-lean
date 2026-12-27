module
public import W1025
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1026P : Nat := 8703330151
def w1026H : Nat := w1026P^346
def w1026N : Nat := 6*w1026H
def w1026Q : Nat := w1026N+1
def w1026U : Nat := 13590*(w1026N/5000)
private theorem w1026BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1026BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1026BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1026BasePrime67 : Nat.Prime 67 := by norm_num
private theorem w1026BasePrime866003 : Nat.Prime 866003 := by norm_num
private theorem w1026BasePrime8703330151 : Nat.Prime 8703330151 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=21) (factorization:=[(2,1),(3,1),(5,2),(67,1),(866003,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1026BasePrime2 | exact w1026BasePrime3 | exact w1026BasePrime5 | exact w1026BasePrime67 | exact w1026BasePrime866003
  · decide +kernel
theorem w1026PrimeP : w1026P.Prime := w1026BasePrime8703330151
theorem w1026PrimeQ : w1026Q.Prime :=
  prime_power_pocklington_fast w1026P 346 w1026Q 2 w1026PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1026Window : intervalExcluded (w1026N+1) w1026U :=
  prime_power_adjacent_window w1026P 345 w1026Q w1026N w1026U 16 2
    w1026PrimeP w1026PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1026Complete : intervalExcluded 2 w1026U :=
  intervalExcluded_join _ _ _ _ w1025Complete w1026Window (by decide +kernel)
theorem gap_at_least_three_w1026 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1026U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1026Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1026PrimeQ
#print axioms w1026Window
#print axioms gap_at_least_three_w1026
end Erdos287
