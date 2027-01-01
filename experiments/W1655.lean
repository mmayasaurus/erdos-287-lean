module
public import W1654
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1655P : Nat := 569562083
def w1655H : Nat := w1655P^406
def w1655N : Nat := 4*w1655H
def w1655Q : Nat := w1655N+1
def w1655U : Nat := 13590*(w1655N/5000)
private theorem w1655BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1655BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1655BasePrime739 : Nat.Prime 739 := by norm_num
private theorem w1655BasePrime4817 : Nat.Prime 4817 := by norm_num
private theorem w1655BasePrime284781041 : Nat.Prime 284781041 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(5,1),(739,1),(4817,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1655BasePrime2 | exact w1655BasePrime5 | exact w1655BasePrime739 | exact w1655BasePrime4817
  · decide +kernel
private theorem w1655BasePrime569562083 : Nat.Prime 569562083 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(284781041,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1655BasePrime2 | exact w1655BasePrime284781041
  · decide +kernel
theorem w1655PrimeP : w1655P.Prime := w1655BasePrime569562083
theorem w1655PrimeQ : w1655Q.Prime :=
  prime_power_pocklington_fast w1655P 406 w1655Q 2 w1655PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1655Window : intervalExcluded (w1655N+1) w1655U :=
  prime_power_adjacent_window w1655P 405 w1655Q w1655N w1655U 10 2
    w1655PrimeP w1655PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1655Complete : intervalExcluded 2 w1655U :=
  intervalExcluded_join _ _ _ _ w1654Complete w1655Window (by decide +kernel)
theorem gap_at_least_three_w1655 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1655U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1655Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1655PrimeQ
#print axioms w1655Window
#print axioms gap_at_least_three_w1655
end Erdos287
