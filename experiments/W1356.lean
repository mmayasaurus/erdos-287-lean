module
public import W1355
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1356P : Nat := 28651840277407
def w1356H : Nat := w1356P^260
def w1356N : Nat := 6*w1356H
def w1356Q : Nat := w1356N+1
def w1356U : Nat := 13590*(w1356N/5000)
private theorem w1356BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1356BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1356BasePrime704279 : Nat.Prime 704279 := by norm_num
private theorem w1356BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1356BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1356BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w1356BasePrime3390209 : Nat.Prime 3390209 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,8),(17,1),(19,1),(41,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1356BasePrime2 | exact w1356BasePrime17 | exact w1356BasePrime19 | exact w1356BasePrime41
  · decide +kernel
private theorem w1356BasePrime6780419 : Nat.Prime 6780419 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3390209,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1356BasePrime2 | exact w1356BasePrime3390209
  · decide +kernel
private theorem w1356BasePrime28651840277407 : Nat.Prime 28651840277407 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,1),(704279,1),(6780419,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1356BasePrime2 | exact w1356BasePrime3 | exact w1356BasePrime704279 | exact w1356BasePrime6780419
  · decide +kernel
theorem w1356PrimeP : w1356P.Prime := w1356BasePrime28651840277407
theorem w1356PrimeQ : w1356Q.Prime :=
  prime_power_pocklington_fast w1356P 260 w1356Q 2 w1356PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1356Window : intervalExcluded (w1356N+1) w1356U :=
  prime_power_adjacent_window w1356P 259 w1356Q w1356N w1356U 16 2
    w1356PrimeP w1356PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1356Complete : intervalExcluded 2 w1356U :=
  intervalExcluded_join _ _ _ _ w1355Complete w1356Window (by decide +kernel)
theorem gap_at_least_three_w1356 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1356U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1356Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1356PrimeQ
#print axioms w1356Window
#print axioms gap_at_least_three_w1356
end Erdos287
