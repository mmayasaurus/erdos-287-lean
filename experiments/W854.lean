module
public import W853
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w854P : Nat := 3238099
def w854H : Nat := w854P^523
def w854N : Nat := 4*w854H
def w854Q : Nat := w854N+1
def w854U : Nat := 13590*(w854N/5000)
private theorem w854BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w854BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w854BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w854BasePrime13163 : Nat.Prime 13163 := by norm_num
private theorem w854BasePrime3238099 : Nat.Prime 3238099 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(41,1),(13163,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w854BasePrime2 | exact w854BasePrime3 | exact w854BasePrime41 | exact w854BasePrime13163
  · decide +kernel
theorem w854PrimeP : w854P.Prime := w854BasePrime3238099
theorem w854PrimeQ : w854Q.Prime :=
  prime_power_pocklington_fast w854P 523 w854Q 2 w854PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w854Window : intervalExcluded (w854N+1) w854U :=
  prime_power_adjacent_window w854P 522 w854Q w854N w854U 10 2
    w854PrimeP w854PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w854Complete : intervalExcluded 2 w854U :=
  intervalExcluded_join _ _ _ _ w853Complete w854Window (by decide +kernel)
theorem gap_at_least_three_w854 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w854U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w854Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w854PrimeQ
#print axioms w854Window
#print axioms gap_at_least_three_w854
end Erdos287
