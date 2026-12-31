module
public import W1451
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1452P : Nat := 458399219
def w1452H : Nat := w1452P^406
def w1452N : Nat := 6*w1452H
def w1452Q : Nat := w1452N+1
def w1452U : Nat := 13590*(w1452N/5000)
private theorem w1452BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1452BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1452BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w1452BasePrime70393 : Nat.Prime 70393 := by norm_num
private theorem w1452BasePrime229199609 : Nat.Prime 229199609 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(11,1),(37,1),(70393,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1452BasePrime2 | exact w1452BasePrime11 | exact w1452BasePrime37 | exact w1452BasePrime70393
  · decide +kernel
private theorem w1452BasePrime458399219 : Nat.Prime 458399219 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(229199609,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1452BasePrime2 | exact w1452BasePrime229199609
  · decide +kernel
theorem w1452PrimeP : w1452P.Prime := w1452BasePrime458399219
theorem w1452PrimeQ : w1452Q.Prime :=
  prime_power_pocklington_fast w1452P 406 w1452Q 2 w1452PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1452Window : intervalExcluded (w1452N+1) w1452U :=
  prime_power_adjacent_window w1452P 405 w1452Q w1452N w1452U 16 2
    w1452PrimeP w1452PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1452Complete : intervalExcluded 2 w1452U :=
  intervalExcluded_join _ _ _ _ w1451Complete w1452Window (by decide +kernel)
theorem gap_at_least_three_w1452 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1452U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1452Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1452PrimeQ
#print axioms w1452Window
#print axioms gap_at_least_three_w1452
end Erdos287
