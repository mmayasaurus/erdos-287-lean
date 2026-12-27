module
public import W886
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w887P : Nat := 2384713
def w887H : Nat := w887P^535
def w887N : Nat := 4*w887H
def w887Q : Nat := w887N+1
def w887U : Nat := 13590*(w887N/5000)
private theorem w887BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w887BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w887BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w887BasePrime3011 : Nat.Prime 3011 := by norm_num
private theorem w887BasePrime2384713 : Nat.Prime 2384713 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,3),(3,2),(11,1),(3011,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w887BasePrime2 | exact w887BasePrime3 | exact w887BasePrime11 | exact w887BasePrime3011
  · decide +kernel
theorem w887PrimeP : w887P.Prime := w887BasePrime2384713
theorem w887PrimeQ : w887Q.Prime :=
  prime_power_pocklington_fast w887P 535 w887Q 2 w887PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w887Window : intervalExcluded (w887N+1) w887U :=
  prime_power_adjacent_window w887P 534 w887Q w887N w887U 10 2
    w887PrimeP w887PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w887Complete : intervalExcluded 2 w887U :=
  intervalExcluded_join _ _ _ _ w886Complete w887Window (by decide +kernel)
theorem gap_at_least_three_w887 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w887U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w887Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w887PrimeQ
#print axioms w887Window
#print axioms gap_at_least_three_w887
end Erdos287
