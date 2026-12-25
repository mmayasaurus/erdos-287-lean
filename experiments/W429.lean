module
public import W428
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w429P : Nat := 3037479463
def w429H : Nat := w429P^351
def w429N : Nat := 6*w429H
def w429Q : Nat := w429N-1
def w429U : Nat := 13590*(w429Q/5000)
private theorem w429BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w429BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w429BasePrime5051 : Nat.Prime 5051 := by norm_num
private theorem w429BasePrime33409 : Nat.Prime 33409 := by norm_num
private theorem w429BasePrime3037479463 : Nat.Prime 3037479463 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,2),(5051,1),(33409,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w429BasePrime2 | exact w429BasePrime3 | exact w429BasePrime5051 | exact w429BasePrime33409
  · decide +kernel
theorem w429PrimeP : w429P.Prime := w429BasePrime3037479463
theorem w429PrimeQ : w429Q.Prime :=
  companion_pair_pocklington w429P 351 w429Q w429N 4 11061 w429PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w429Window : intervalExcluded (w429Q+1) w429U :=
  prime_power_adjacent_window_both w429Q 0 w429P 350 w429Q w429U 2 16
    w429PrimeQ w429PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w429Complete : intervalExcluded 2 w429U :=
  intervalExcluded_join _ _ _ _ w428Complete w429Window (by decide +kernel)
theorem gap_at_least_three_w429 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w429U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w429Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w429PrimeQ
#print axioms w429Window
#print axioms gap_at_least_three_w429
end Erdos287
