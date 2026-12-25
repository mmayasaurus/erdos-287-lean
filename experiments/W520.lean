module
public import W519
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w520P : Nat := 564258209
def w520H : Nat := w520P^382
def w520N : Nat := 6*w520H
def w520Q : Nat := w520N+1
def w520U : Nat := 13590*(w520N/5000)
private theorem w520BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w520BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w520BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w520BasePrime38669 : Nat.Prime 38669 := by norm_num
private theorem w520BasePrime4408267 : Nat.Prime 4408267 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,1),(19,1),(38669,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w520BasePrime2 | exact w520BasePrime3 | exact w520BasePrime19 | exact w520BasePrime38669
  · decide +kernel
private theorem w520BasePrime17633069 : Nat.Prime 17633069 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(4408267,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w520BasePrime2 | exact w520BasePrime4408267
  · decide +kernel
private theorem w520BasePrime564258209 : Nat.Prime 564258209 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,5),(17633069,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w520BasePrime2 | exact w520BasePrime17633069
  · decide +kernel
theorem w520PrimeP : w520P.Prime := w520BasePrime564258209
theorem w520PrimeQ : w520Q.Prime :=
  prime_power_pocklington_fast w520P 382 w520Q 2 w520PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w520Window : intervalExcluded (w520N+1) w520U :=
  prime_power_adjacent_window w520P 381 w520Q w520N w520U 16 2
    w520PrimeP w520PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w520Complete : intervalExcluded 2 w520U :=
  intervalExcluded_join _ _ _ _ w519Complete w520Window (by decide +kernel)
theorem gap_at_least_three_w520 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w520U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w520Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w520PrimeQ
#print axioms w520Window
#print axioms gap_at_least_three_w520
end Erdos287
