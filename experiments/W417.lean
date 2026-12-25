module
public import W416
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w417P : Nat := 264727607
def w417H : Nat := w417P^395
def w417N : Nat := 2*w417H
def w417Q : Nat := w417N+1
def w417U : Nat := 13590*(w417N/5000)
private theorem w417BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w417BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w417BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w417BasePrime925621 : Nat.Prime 925621 := by norm_num
private theorem w417BasePrime264727607 : Nat.Prime 264727607 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(11,1),(13,1),(925621,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w417BasePrime2 | exact w417BasePrime11 | exact w417BasePrime13 | exact w417BasePrime925621
  · decide +kernel
theorem w417PrimeP : w417P.Prime := w417BasePrime264727607
theorem w417PrimeQ : w417Q.Prime :=
  prime_power_pocklington_fast w417P 395 w417Q 2 w417PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w417Window : intervalExcluded (w417N+1) w417U :=
  prime_power_adjacent_window w417P 394 w417Q w417N w417U 5 2
    w417PrimeP w417PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w417Complete : intervalExcluded 2 w417U :=
  intervalExcluded_join _ _ _ _ w416Complete w417Window (by decide +kernel)
theorem gap_at_least_three_w417 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w417U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w417Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w417PrimeQ
#print axioms w417Window
#print axioms gap_at_least_three_w417
end Erdos287
