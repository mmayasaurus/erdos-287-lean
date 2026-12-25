module
public import W567
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w568P : Nat := 12306029
def w568H : Nat := w568P^473
def w568N : Nat := 2*w568H
def w568Q : Nat := w568N+1
def w568U : Nat := 13590*(w568N/5000)
private theorem w568BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w568BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w568BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w568BasePrime103 : Nat.Prime 103 := by norm_num
private theorem w568BasePrime251 : Nat.Prime 251 := by norm_num
private theorem w568BasePrime12306029 : Nat.Prime 12306029 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,2),(7,1),(17,1),(103,1),(251,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w568BasePrime2 | exact w568BasePrime7 | exact w568BasePrime17 | exact w568BasePrime103 | exact w568BasePrime251
  · decide +kernel
theorem w568PrimeP : w568P.Prime := w568BasePrime12306029
theorem w568PrimeQ : w568Q.Prime :=
  prime_power_pocklington_fast w568P 473 w568Q 2 w568PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w568Window : intervalExcluded (w568N+1) w568U :=
  prime_power_adjacent_window w568P 472 w568Q w568N w568U 5 2
    w568PrimeP w568PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w568Complete : intervalExcluded 2 w568U :=
  intervalExcluded_join _ _ _ _ w567Complete w568Window (by decide +kernel)
theorem gap_at_least_three_w568 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w568U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w568Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w568PrimeQ
#print axioms w568Window
#print axioms gap_at_least_three_w568
end Erdos287
