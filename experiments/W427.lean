module
public import W426
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w427P : Nat := 67791287
def w427H : Nat := w427P^425
def w427N : Nat := 6*w427H
def w427Q : Nat := w427N+1
def w427U : Nat := 13590*(w427N/5000)
private theorem w427BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w427BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w427BasePrime826723 : Nat.Prime 826723 := by norm_num
private theorem w427BasePrime67791287 : Nat.Prime 67791287 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(41,1),(826723,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w427BasePrime2 | exact w427BasePrime41 | exact w427BasePrime826723
  · decide +kernel
theorem w427PrimeP : w427P.Prime := w427BasePrime67791287
theorem w427PrimeQ : w427Q.Prime :=
  prime_power_pocklington_fast w427P 425 w427Q 2 w427PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w427Window : intervalExcluded (w427N+1) w427U :=
  prime_power_adjacent_window w427P 424 w427Q w427N w427U 16 2
    w427PrimeP w427PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w427Complete : intervalExcluded 2 w427U :=
  intervalExcluded_join _ _ _ _ w426Complete w427Window (by decide +kernel)
theorem gap_at_least_three_w427 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w427U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w427Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w427PrimeQ
#print axioms w427Window
#print axioms gap_at_least_three_w427
end Erdos287
