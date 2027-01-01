module
public import W1702
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1703P : Nat := 1201117769557
def w1703H : Nat := w1703P^295
def w1703N : Nat := 4*w1703H
def w1703Q : Nat := w1703N+1
def w1703U : Nat := 13590*(w1703N/5000)
private theorem w1703BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1703BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1703BasePrime2971 : Nat.Prime 2971 := by norm_num
private theorem w1703BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1703BasePrime127 : Nat.Prime 127 := by norm_num
private theorem w1703BasePrime6029 : Nat.Prime 6029 := by norm_num
private theorem w1703BasePrime33690053 : Nat.Prime 33690053 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,2),(11,1),(127,1),(6029,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1703BasePrime2 | exact w1703BasePrime11 | exact w1703BasePrime127 | exact w1703BasePrime6029
  · decide +kernel
private theorem w1703BasePrime1201117769557 : Nat.Prime 1201117769557 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(2971,1),(33690053,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1703BasePrime2 | exact w1703BasePrime3 | exact w1703BasePrime2971 | exact w1703BasePrime33690053
  · decide +kernel
theorem w1703PrimeP : w1703P.Prime := w1703BasePrime1201117769557
theorem w1703PrimeQ : w1703Q.Prime :=
  prime_power_pocklington_fast w1703P 295 w1703Q 2 w1703PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1703Window : intervalExcluded (w1703N+1) w1703U :=
  prime_power_adjacent_window w1703P 294 w1703Q w1703N w1703U 10 2
    w1703PrimeP w1703PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1703Complete : intervalExcluded 2 w1703U :=
  intervalExcluded_join _ _ _ _ w1702Complete w1703Window (by decide +kernel)
theorem gap_at_least_three_w1703 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1703U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1703Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1703PrimeQ
#print axioms w1703Window
#print axioms gap_at_least_three_w1703
end Erdos287
