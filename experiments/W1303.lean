module
public import W1302
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w1303P : Nat := 56873291
def w1303H : Nat := w1303P^450
def w1303N : Nat := 2*w1303H
def w1303Q : Nat := w1303N-1
def w1303U : Nat := 13590*(w1303Q/5000)
private theorem w1303BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1303BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1303BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w1303BasePrime121007 : Nat.Prime 121007 := by norm_num
private theorem w1303BasePrime56873291 : Nat.Prime 56873291 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(47,1),(121007,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1303BasePrime2 | exact w1303BasePrime5 | exact w1303BasePrime47 | exact w1303BasePrime121007
  · decide +kernel
theorem w1303PrimeP : w1303P.Prime := w1303BasePrime56873291
theorem w1303PrimeQ : w1303Q.Prime :=
  companion_pair_pocklington w1303P 450 w1303Q w1303N 21 11595 w1303PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1303Window : intervalExcluded (w1303Q+1) w1303U :=
  prime_power_adjacent_window_both w1303Q 0 w1303P 449 w1303Q w1303U 2 5
    w1303PrimeQ w1303PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1303Complete : intervalExcluded 2 w1303U :=
  intervalExcluded_join _ _ _ _ w1302Complete w1303Window (by decide +kernel)
theorem gap_at_least_three_w1303 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1303U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1303Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1303PrimeQ
#print axioms w1303Window
#print axioms gap_at_least_three_w1303
end Erdos287
