module
public import W1059
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1060P : Nat := 43596373
def w1060H : Nat := w1060P^451
def w1060N : Nat := 6*w1060H
def w1060Q : Nat := w1060N+1
def w1060U : Nat := 13590*(w1060N/5000)
private theorem w1060BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1060BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1060BasePrime1721 : Nat.Prime 1721 := by norm_num
private theorem w1060BasePrime2111 : Nat.Prime 2111 := by norm_num
private theorem w1060BasePrime43596373 : Nat.Prime 43596373 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,2),(3,1),(1721,1),(2111,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1060BasePrime2 | exact w1060BasePrime3 | exact w1060BasePrime1721 | exact w1060BasePrime2111
  · decide +kernel
theorem w1060PrimeP : w1060P.Prime := w1060BasePrime43596373
theorem w1060PrimeQ : w1060Q.Prime :=
  prime_power_pocklington_fast w1060P 451 w1060Q 2 w1060PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1060Window : intervalExcluded (w1060N+1) w1060U :=
  prime_power_adjacent_window w1060P 450 w1060Q w1060N w1060U 16 2
    w1060PrimeP w1060PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1060Complete : intervalExcluded 2 w1060U :=
  intervalExcluded_join _ _ _ _ w1059Complete w1060Window (by decide +kernel)
theorem gap_at_least_three_w1060 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1060U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1060Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1060PrimeQ
#print axioms w1060Window
#print axioms gap_at_least_three_w1060
end Erdos287
