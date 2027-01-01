module
public import W1656
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1657P : Nat := 645989072171
def w1657H : Nat := w1657P^301
def w1657N : Nat := 8*w1657H
def w1657Q : Nat := w1657N+1
def w1657U : Nat := 13590*(w1657N/5000)
private theorem w1657BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1657BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1657BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1657BasePrime1753 : Nat.Prime 1753 := by norm_num
private theorem w1657BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1657BasePrime53 : Nat.Prime 53 := by norm_num
private theorem w1657BasePrime4457 : Nat.Prime 4457 := by norm_num
private theorem w1657BasePrime2834653 : Nat.Prime 2834653 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,1),(53,1),(4457,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1657BasePrime2 | exact w1657BasePrime3 | exact w1657BasePrime53 | exact w1657BasePrime4457
  · decide +kernel
private theorem w1657BasePrime645989072171 : Nat.Prime 645989072171 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(13,1),(1753,1),(2834653,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1657BasePrime2 | exact w1657BasePrime5 | exact w1657BasePrime13 | exact w1657BasePrime1753 | exact w1657BasePrime2834653
  · decide +kernel
theorem w1657PrimeP : w1657P.Prime := w1657BasePrime645989072171
theorem w1657PrimeQ : w1657Q.Prime :=
  prime_power_pocklington_fast w1657P 301 w1657Q 2 w1657PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1657Window : intervalExcluded (w1657N+1) w1657U :=
  prime_power_adjacent_window w1657P 300 w1657Q w1657N w1657U 21 2
    w1657PrimeP w1657PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1657Complete : intervalExcluded 2 w1657U :=
  intervalExcluded_join _ _ _ _ w1656Complete w1657Window (by decide +kernel)
theorem gap_at_least_three_w1657 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1657U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1657Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1657PrimeQ
#print axioms w1657Window
#print axioms gap_at_least_three_w1657
end Erdos287
