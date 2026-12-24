module
public import W332
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w333P : Nat := 5208179
def w333H : Nat := w333P^493
def w333N : Nat := 2*w333H
def w333Q : Nat := w333N+1
def w333U : Nat := 13590*(w333N/5000)
private theorem w333BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w333BasePrime67 : Nat.Prime 67 := by norm_num
private theorem w333BasePrime38867 : Nat.Prime 38867 := by norm_num
private theorem w333BasePrime5208179 : Nat.Prime 5208179 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(67,1),(38867,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w333BasePrime2 | exact w333BasePrime67 | exact w333BasePrime38867
  · decide +kernel
theorem w333PrimeP : w333P.Prime := w333BasePrime5208179
theorem w333PrimeQ : w333Q.Prime :=
  prime_power_pocklington_fast w333P 493 w333Q 2 w333PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w333Window : intervalExcluded (w333N+1) w333U :=
  prime_power_adjacent_window w333P 492 w333Q w333N w333U 5 2
    w333PrimeP w333PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w333Complete : intervalExcluded 2 w333U :=
  intervalExcluded_join _ _ _ _ w332Complete w333Window (by decide +kernel)
theorem gap_at_least_three_w333 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w333U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w333Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w333PrimeQ
#print axioms w333Window
#print axioms gap_at_least_three_w333
end Erdos287
