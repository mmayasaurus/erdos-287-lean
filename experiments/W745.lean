module
public import W744
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w745P : Nat := 1492750729
def w745H : Nat := w745P^369
def w745N : Nat := 4*w745H
def w745Q : Nat := w745N+1
def w745U : Nat := 13590*(w745N/5000)
private theorem w745BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w745BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w745BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w745BasePrime211 : Nat.Prime 211 := by norm_num
private theorem w745BasePrime4679 : Nat.Prime 4679 := by norm_num
private theorem w745BasePrime1492750729 : Nat.Prime 1492750729 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=17) (factorization:=[(2,3),(3,3),(7,1),(211,1),(4679,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w745BasePrime2 | exact w745BasePrime3 | exact w745BasePrime7 | exact w745BasePrime211 | exact w745BasePrime4679
  · decide +kernel
theorem w745PrimeP : w745P.Prime := w745BasePrime1492750729
theorem w745PrimeQ : w745Q.Prime :=
  prime_power_pocklington_fast w745P 369 w745Q 2 w745PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w745Window : intervalExcluded (w745N+1) w745U :=
  prime_power_adjacent_window w745P 368 w745Q w745N w745U 10 2
    w745PrimeP w745PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w745Complete : intervalExcluded 2 w745U :=
  intervalExcluded_join _ _ _ _ w744Complete w745Window (by decide +kernel)
theorem gap_at_least_three_w745 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w745U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w745Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w745PrimeQ
#print axioms w745Window
#print axioms gap_at_least_three_w745
end Erdos287
