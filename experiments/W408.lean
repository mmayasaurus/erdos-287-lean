module
public import W407
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w408P : Nat := 8148737
def w408H : Nat := w408P^481
def w408N : Nat := 6*w408H
def w408Q : Nat := w408N+1
def w408U : Nat := 13590*(w408N/5000)
private theorem w408BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w408BasePrime139 : Nat.Prime 139 := by norm_num
private theorem w408BasePrime229 : Nat.Prime 229 := by norm_num
private theorem w408BasePrime8148737 : Nat.Prime 8148737 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,8),(139,1),(229,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w408BasePrime2 | exact w408BasePrime139 | exact w408BasePrime229
  · decide +kernel
theorem w408PrimeP : w408P.Prime := w408BasePrime8148737
theorem w408PrimeQ : w408Q.Prime :=
  prime_power_pocklington_fast w408P 481 w408Q 2 w408PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w408Window : intervalExcluded (w408N+1) w408U :=
  prime_power_adjacent_window w408P 480 w408Q w408N w408U 16 2
    w408PrimeP w408PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w408Complete : intervalExcluded 2 w408U :=
  intervalExcluded_join _ _ _ _ w407Complete w408Window (by decide +kernel)
theorem gap_at_least_three_w408 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w408U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w408Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w408PrimeQ
#print axioms w408Window
#print axioms gap_at_least_three_w408
end Erdos287
