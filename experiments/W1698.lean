module
public import W1697
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1698P : Nat := 155104063
def w1698H : Nat := w1698P^435
def w1698N : Nat := 4*w1698H
def w1698Q : Nat := w1698N+1
def w1698U : Nat := 13590*(w1698N/5000)
private theorem w1698BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1698BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1698BasePrime67 : Nat.Prime 67 := by norm_num
private theorem w1698BasePrime385831 : Nat.Prime 385831 := by norm_num
private theorem w1698BasePrime155104063 : Nat.Prime 155104063 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(67,1),(385831,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1698BasePrime2 | exact w1698BasePrime3 | exact w1698BasePrime67 | exact w1698BasePrime385831
  · decide +kernel
theorem w1698PrimeP : w1698P.Prime := w1698BasePrime155104063
theorem w1698PrimeQ : w1698Q.Prime :=
  prime_power_pocklington_fast w1698P 435 w1698Q 2 w1698PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1698Window : intervalExcluded (w1698N+1) w1698U :=
  prime_power_adjacent_window w1698P 434 w1698Q w1698N w1698U 10 2
    w1698PrimeP w1698PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1698Complete : intervalExcluded 2 w1698U :=
  intervalExcluded_join _ _ _ _ w1697Complete w1698Window (by decide +kernel)
theorem gap_at_least_three_w1698 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1698U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1698Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1698PrimeQ
#print axioms w1698Window
#print axioms gap_at_least_three_w1698
end Erdos287
