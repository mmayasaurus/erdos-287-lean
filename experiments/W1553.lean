module
public import W1552
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1553P : Nat := 103503847
def w1553H : Nat := w1553P^441
def w1553N : Nat := 4*w1553H
def w1553Q : Nat := w1553N+1
def w1553U : Nat := 13590*(w1553N/5000)
private theorem w1553BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1553BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1553BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1553BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1553BasePrime19603 : Nat.Prime 19603 := by norm_num
private theorem w1553BasePrime17250641 : Nat.Prime 17250641 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(5,1),(11,1),(19603,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1553BasePrime2 | exact w1553BasePrime5 | exact w1553BasePrime11 | exact w1553BasePrime19603
  · decide +kernel
private theorem w1553BasePrime103503847 : Nat.Prime 103503847 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(17250641,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1553BasePrime2 | exact w1553BasePrime3 | exact w1553BasePrime17250641
  · decide +kernel
theorem w1553PrimeP : w1553P.Prime := w1553BasePrime103503847
theorem w1553PrimeQ : w1553Q.Prime :=
  prime_power_pocklington_fast w1553P 441 w1553Q 2 w1553PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1553Window : intervalExcluded (w1553N+1) w1553U :=
  prime_power_adjacent_window w1553P 440 w1553Q w1553N w1553U 10 2
    w1553PrimeP w1553PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1553Complete : intervalExcluded 2 w1553U :=
  intervalExcluded_join _ _ _ _ w1552Complete w1553Window (by decide +kernel)
theorem gap_at_least_three_w1553 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1553U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1553Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1553PrimeQ
#print axioms w1553Window
#print axioms gap_at_least_three_w1553
end Erdos287
