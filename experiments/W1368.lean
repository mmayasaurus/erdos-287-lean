module
public import W1367
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1368P : Nat := 8320246841
def w1368H : Nat := w1368P^353
def w1368N : Nat := 6*w1368H
def w1368Q : Nat := w1368N+1
def w1368U : Nat := 13590*(w1368N/5000)
private theorem w1368BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1368BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1368BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1368BasePrime389 : Nat.Prime 389 := by norm_num
private theorem w1368BasePrime557 : Nat.Prime 557 := by norm_num
private theorem w1368BasePrime3466769 : Nat.Prime 3466769 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(389,1),(557,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1368BasePrime2 | exact w1368BasePrime389 | exact w1368BasePrime557
  · decide +kernel
private theorem w1368BasePrime6933539 : Nat.Prime 6933539 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3466769,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1368BasePrime2 | exact w1368BasePrime3466769
  · decide +kernel
private theorem w1368BasePrime208006171 : Nat.Prime 208006171 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(5,1),(6933539,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1368BasePrime2 | exact w1368BasePrime3 | exact w1368BasePrime5 | exact w1368BasePrime6933539
  · decide +kernel
private theorem w1368BasePrime8320246841 : Nat.Prime 8320246841 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(5,1),(208006171,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1368BasePrime2 | exact w1368BasePrime5 | exact w1368BasePrime208006171
  · decide +kernel
theorem w1368PrimeP : w1368P.Prime := w1368BasePrime8320246841
theorem w1368PrimeQ : w1368Q.Prime :=
  prime_power_pocklington_fast w1368P 353 w1368Q 2 w1368PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1368Window : intervalExcluded (w1368N+1) w1368U :=
  prime_power_adjacent_window w1368P 352 w1368Q w1368N w1368U 16 2
    w1368PrimeP w1368PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1368Complete : intervalExcluded 2 w1368U :=
  intervalExcluded_join _ _ _ _ w1367Complete w1368Window (by decide +kernel)
theorem gap_at_least_three_w1368 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1368U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1368Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1368PrimeQ
#print axioms w1368Window
#print axioms gap_at_least_three_w1368
end Erdos287
