module
public import W221
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w222P : Nat := 1841865546419
def w222H : Nat := w222P^268
def w222N : Nat := 10*w222H
def w222Q : Nat := w222N+1
def w222U : Nat := 13590*(w222N/5000)
private theorem w222BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w222BasePrime66947 : Nat.Prime 66947 := by norm_num
private theorem w222BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w222BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w222BasePrime76423 : Nat.Prime 76423 := by norm_num
private theorem w222BasePrime2292691 : Nat.Prime 2292691 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(3,1),(5,1),(76423,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w222BasePrime2 | exact w222BasePrime3 | exact w222BasePrime5 | exact w222BasePrime76423
  · decide +kernel
private theorem w222BasePrime13756147 : Nat.Prime 13756147 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(2292691,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w222BasePrime2 | exact w222BasePrime3 | exact w222BasePrime2292691
  · decide +kernel
private theorem w222BasePrime1841865546419 : Nat.Prime 1841865546419 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(66947,1),(13756147,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w222BasePrime2 | exact w222BasePrime66947 | exact w222BasePrime13756147
  · decide +kernel
theorem w222PrimeP : w222P.Prime := w222BasePrime1841865546419
theorem w222PrimeQ : w222Q.Prime :=
  prime_power_pocklington_fast w222P 268 w222Q 2 w222PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w222Window : intervalExcluded (w222N+1) w222U :=
  prime_power_adjacent_window w222P 267 w222Q w222N w222U 27 2
    w222PrimeP w222PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w222Complete : intervalExcluded 2 w222U :=
  intervalExcluded_join _ _ _ _ w221Complete w222Window (by decide +kernel)
theorem gap_at_least_three_w222 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w222U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w222Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w222PrimeQ
#print axioms w222Window
#print axioms gap_at_least_three_w222
end Erdos287
