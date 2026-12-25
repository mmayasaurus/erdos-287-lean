module
public import W638
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w639P : Nat := 35475535783
def w639H : Nat := w639P^319
def w639N : Nat := 6*w639H
def w639Q : Nat := w639N+1
def w639U : Nat := 13590*(w639N/5000)
private theorem w639BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w639BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w639BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w639BasePrime1543 : Nat.Prime 1543 := by norm_num
private theorem w639BasePrime41203 : Nat.Prime 41203 := by norm_num
private theorem w639BasePrime35475535783 : Nat.Prime 35475535783 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(31,1),(1543,1),(41203,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w639BasePrime2 | exact w639BasePrime3 | exact w639BasePrime31 | exact w639BasePrime1543 | exact w639BasePrime41203
  · decide +kernel
theorem w639PrimeP : w639P.Prime := w639BasePrime35475535783
theorem w639PrimeQ : w639Q.Prime :=
  prime_power_pocklington_fast w639P 319 w639Q 2 w639PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w639Window : intervalExcluded (w639N+1) w639U :=
  prime_power_adjacent_window w639P 318 w639Q w639N w639U 16 2
    w639PrimeP w639PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w639Complete : intervalExcluded 2 w639U :=
  intervalExcluded_join _ _ _ _ w638Complete w639Window (by decide +kernel)
theorem gap_at_least_three_w639 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w639U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w639Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w639PrimeQ
#print axioms w639Window
#print axioms gap_at_least_three_w639
end Erdos287
