module
public import W1721
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1722P : Nat := 47190553
def w1722H : Nat := w1722P^465
def w1722N : Nat := 4*w1722H
def w1722Q : Nat := w1722N+1
def w1722U : Nat := 13590*(w1722N/5000)
private theorem w1722BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1722BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1722BasePrime1213 : Nat.Prime 1213 := by norm_num
private theorem w1722BasePrime1621 : Nat.Prime 1621 := by norm_num
private theorem w1722BasePrime47190553 : Nat.Prime 47190553 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,1),(1213,1),(1621,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1722BasePrime2 | exact w1722BasePrime3 | exact w1722BasePrime1213 | exact w1722BasePrime1621
  · decide +kernel
theorem w1722PrimeP : w1722P.Prime := w1722BasePrime47190553
theorem w1722PrimeQ : w1722Q.Prime :=
  prime_power_pocklington_fast w1722P 465 w1722Q 2 w1722PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1722Window : intervalExcluded (w1722N+1) w1722U :=
  prime_power_adjacent_window w1722P 464 w1722Q w1722N w1722U 10 2
    w1722PrimeP w1722PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1722Complete : intervalExcluded 2 w1722U :=
  intervalExcluded_join _ _ _ _ w1721Complete w1722Window (by decide +kernel)
theorem gap_at_least_three_w1722 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1722U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1722Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1722PrimeQ
#print axioms w1722Window
#print axioms gap_at_least_three_w1722
end Erdos287
