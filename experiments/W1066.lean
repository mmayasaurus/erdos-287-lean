module
public import W1065
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1066P : Nat := 5109253613
def w1066H : Nat := w1066P^355
def w1066N : Nat := 6*w1066H
def w1066Q : Nat := w1066N+1
def w1066U : Nat := 13590*(w1066N/5000)
private theorem w1066BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1066BasePrime103 : Nat.Prime 103 := by norm_num
private theorem w1066BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1066BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1066BasePrime1531 : Nat.Prime 1531 := by norm_num
private theorem w1066BasePrime12401101 : Nat.Prime 12401101 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,4),(5,2),(1531,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1066BasePrime2 | exact w1066BasePrime3 | exact w1066BasePrime5 | exact w1066BasePrime1531
  · decide +kernel
private theorem w1066BasePrime5109253613 : Nat.Prime 5109253613 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(103,1),(12401101,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1066BasePrime2 | exact w1066BasePrime103 | exact w1066BasePrime12401101
  · decide +kernel
theorem w1066PrimeP : w1066P.Prime := w1066BasePrime5109253613
theorem w1066PrimeQ : w1066Q.Prime :=
  prime_power_pocklington_fast w1066P 355 w1066Q 2 w1066PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1066Window : intervalExcluded (w1066N+1) w1066U :=
  prime_power_adjacent_window w1066P 354 w1066Q w1066N w1066U 16 2
    w1066PrimeP w1066PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1066Complete : intervalExcluded 2 w1066U :=
  intervalExcluded_join _ _ _ _ w1065Complete w1066Window (by decide +kernel)
theorem gap_at_least_three_w1066 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1066U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1066Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1066PrimeQ
#print axioms w1066Window
#print axioms gap_at_least_three_w1066
end Erdos287
