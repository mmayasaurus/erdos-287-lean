module
public import W220
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w221P : Nat := 231531319
def w221H : Nat := w221P^393
def w221N : Nat := 4*w221H
def w221Q : Nat := w221N+1
def w221U : Nat := 13590*(w221N/5000)
private theorem w221BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w221BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w221BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w221BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w221BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w221BasePrime4287617 : Nat.Prime 4287617 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,7),(19,1),(41,1),(43,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w221BasePrime2 | exact w221BasePrime19 | exact w221BasePrime41 | exact w221BasePrime43
  · decide +kernel
private theorem w221BasePrime231531319 : Nat.Prime 231531319 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,3),(4287617,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w221BasePrime2 | exact w221BasePrime3 | exact w221BasePrime4287617
  · decide +kernel
theorem w221PrimeP : w221P.Prime := w221BasePrime231531319
theorem w221PrimeQ : w221Q.Prime :=
  prime_power_pocklington_fast w221P 393 w221Q 2 w221PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w221Window : intervalExcluded (w221N+1) w221U :=
  prime_power_adjacent_window w221P 392 w221Q w221N w221U 10 2
    w221PrimeP w221PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w221Complete : intervalExcluded 2 w221U :=
  intervalExcluded_join _ _ _ _ w220Complete w221Window (by decide +kernel)
theorem gap_at_least_three_w221 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w221U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w221Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w221PrimeQ
#print axioms w221Window
#print axioms gap_at_least_three_w221
end Erdos287
