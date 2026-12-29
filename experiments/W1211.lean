module
public import W1210
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1211P : Nat := 10777111
def w1211H : Nat := w1211P^494
def w1211N : Nat := 6*w1211H
def w1211Q : Nat := w1211N+1
def w1211U : Nat := 13590*(w1211N/5000)
private theorem w1211BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1211BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1211BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1211BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1211BasePrime15619 : Nat.Prime 15619 := by norm_num
private theorem w1211BasePrime10777111 : Nat.Prime 10777111 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(5,1),(23,1),(15619,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1211BasePrime2 | exact w1211BasePrime3 | exact w1211BasePrime5 | exact w1211BasePrime23 | exact w1211BasePrime15619
  · decide +kernel
theorem w1211PrimeP : w1211P.Prime := w1211BasePrime10777111
theorem w1211PrimeQ : w1211Q.Prime :=
  prime_power_pocklington_fast w1211P 494 w1211Q 2 w1211PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1211Window : intervalExcluded (w1211N+1) w1211U :=
  prime_power_adjacent_window w1211P 493 w1211Q w1211N w1211U 16 2
    w1211PrimeP w1211PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1211Complete : intervalExcluded 2 w1211U :=
  intervalExcluded_join _ _ _ _ w1210Complete w1211Window (by decide +kernel)
theorem gap_at_least_three_w1211 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1211U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1211Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1211PrimeQ
#print axioms w1211Window
#print axioms gap_at_least_three_w1211
end Erdos287
