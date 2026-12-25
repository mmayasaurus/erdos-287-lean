module
public import W618
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w619P : Nat := 26362433
def w619H : Nat := w619P^453
def w619N : Nat := 2*w619H
def w619Q : Nat := w619N+1
def w619U : Nat := 13590*(w619N/5000)
private theorem w619BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w619BasePrime173 : Nat.Prime 173 := by norm_num
private theorem w619BasePrime2381 : Nat.Prime 2381 := by norm_num
private theorem w619BasePrime26362433 : Nat.Prime 26362433 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,6),(173,1),(2381,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w619BasePrime2 | exact w619BasePrime173 | exact w619BasePrime2381
  · decide +kernel
theorem w619PrimeP : w619P.Prime := w619BasePrime26362433
theorem w619PrimeQ : w619Q.Prime :=
  prime_power_pocklington_fast w619P 453 w619Q 2 w619PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w619Window : intervalExcluded (w619N+1) w619U :=
  prime_power_adjacent_window w619P 452 w619Q w619N w619U 5 2
    w619PrimeP w619PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w619Complete : intervalExcluded 2 w619U :=
  intervalExcluded_join _ _ _ _ w618Complete w619Window (by decide +kernel)
theorem gap_at_least_three_w619 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w619U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w619Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w619PrimeQ
#print axioms w619Window
#print axioms gap_at_least_three_w619
end Erdos287
