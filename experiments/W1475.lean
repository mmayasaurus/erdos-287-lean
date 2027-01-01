module
public import W1474
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1475P : Nat := 13788023
def w1475H : Nat := w1475P^493
def w1475N : Nat := 2*w1475H
def w1475Q : Nat := w1475N+1
def w1475U : Nat := 13590*(w1475N/5000)
private theorem w1475BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1475BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1475BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1475BasePrime107 : Nat.Prime 107 := by norm_num
private theorem w1475BasePrime379 : Nat.Prime 379 := by norm_num
private theorem w1475BasePrime6894011 : Nat.Prime 6894011 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(17,1),(107,1),(379,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1475BasePrime2 | exact w1475BasePrime5 | exact w1475BasePrime17 | exact w1475BasePrime107 | exact w1475BasePrime379
  · decide +kernel
private theorem w1475BasePrime13788023 : Nat.Prime 13788023 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(6894011,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1475BasePrime2 | exact w1475BasePrime6894011
  · decide +kernel
theorem w1475PrimeP : w1475P.Prime := w1475BasePrime13788023
theorem w1475PrimeQ : w1475Q.Prime :=
  prime_power_pocklington_fast w1475P 493 w1475Q 2 w1475PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1475Window : intervalExcluded (w1475N+1) w1475U :=
  prime_power_adjacent_window w1475P 492 w1475Q w1475N w1475U 5 2
    w1475PrimeP w1475PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1475Complete : intervalExcluded 2 w1475U :=
  intervalExcluded_join _ _ _ _ w1474Complete w1475Window (by decide +kernel)
theorem gap_at_least_three_w1475 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1475U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1475Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1475PrimeQ
#print axioms w1475Window
#print axioms gap_at_least_three_w1475
end Erdos287
