module
public import W363
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w364P : Nat := 15638947
def w364H : Nat := w364P^461
def w364N : Nat := 6*w364H
def w364Q : Nat := w364N+1
def w364U : Nat := 13590*(w364N/5000)
private theorem w364BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w364BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w364BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w364BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w364BasePrime311 : Nat.Prime 311 := by norm_num
private theorem w364BasePrime15638947 : Nat.Prime 15638947 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(17,2),(29,1),(311,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w364BasePrime2 | exact w364BasePrime3 | exact w364BasePrime17 | exact w364BasePrime29 | exact w364BasePrime311
  · decide +kernel
theorem w364PrimeP : w364P.Prime := w364BasePrime15638947
theorem w364PrimeQ : w364Q.Prime :=
  prime_power_pocklington_fast w364P 461 w364Q 2 w364PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w364Window : intervalExcluded (w364N+1) w364U :=
  prime_power_adjacent_window w364P 460 w364Q w364N w364U 16 2
    w364PrimeP w364PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w364Complete : intervalExcluded 2 w364U :=
  intervalExcluded_join _ _ _ _ w363Complete w364Window (by decide +kernel)
theorem gap_at_least_three_w364 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w364U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w364Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w364PrimeQ
#print axioms w364Window
#print axioms gap_at_least_three_w364
end Erdos287
