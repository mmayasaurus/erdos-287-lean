module
public import W1014
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1015P : Nat := 3756883223
def w1015H : Nat := w1015P^359
def w1015N : Nat := 8*w1015H
def w1015Q : Nat := w1015N+1
def w1015U : Nat := 13590*(w1015N/5000)
private theorem w1015BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1015BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1015BasePrime479 : Nat.Prime 479 := by norm_num
private theorem w1015BasePrime392159 : Nat.Prime 392159 := by norm_num
private theorem w1015BasePrime1878441611 : Nat.Prime 1878441611 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(5,1),(479,1),(392159,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1015BasePrime2 | exact w1015BasePrime5 | exact w1015BasePrime479 | exact w1015BasePrime392159
  · decide +kernel
private theorem w1015BasePrime3756883223 : Nat.Prime 3756883223 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(1878441611,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1015BasePrime2 | exact w1015BasePrime1878441611
  · decide +kernel
theorem w1015PrimeP : w1015P.Prime := w1015BasePrime3756883223
theorem w1015PrimeQ : w1015Q.Prime :=
  prime_power_pocklington_fast w1015P 359 w1015Q 2 w1015PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1015Window : intervalExcluded (w1015N+1) w1015U :=
  prime_power_adjacent_window w1015P 358 w1015Q w1015N w1015U 21 2
    w1015PrimeP w1015PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1015Complete : intervalExcluded 2 w1015U :=
  intervalExcluded_join _ _ _ _ w1014Complete w1015Window (by decide +kernel)
theorem gap_at_least_three_w1015 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1015U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1015Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1015PrimeQ
#print axioms w1015Window
#print axioms gap_at_least_three_w1015
end Erdos287
