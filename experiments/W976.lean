module
public import W975
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w976P : Nat := 22364335222709
def w976H : Nat := w976P^257
def w976N : Nat := 2*w976H
def w976Q : Nat := w976N+1
def w976U : Nat := 13590*(w976N/5000)
private theorem w976BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w976BasePrime293 : Nat.Prime 293 := by norm_num
private theorem w976BasePrime547 : Nat.Prime 547 := by norm_num
private theorem w976BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w976BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w976BasePrime53017 : Nat.Prime 53017 := by norm_num
private theorem w976BasePrime34885187 : Nat.Prime 34885187 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(7,1),(47,1),(53017,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w976BasePrime2 | exact w976BasePrime7 | exact w976BasePrime47 | exact w976BasePrime53017
  · decide +kernel
private theorem w976BasePrime22364335222709 : Nat.Prime 22364335222709 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(293,1),(547,1),(34885187,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w976BasePrime2 | exact w976BasePrime293 | exact w976BasePrime547 | exact w976BasePrime34885187
  · decide +kernel
theorem w976PrimeP : w976P.Prime := w976BasePrime22364335222709
theorem w976PrimeQ : w976Q.Prime :=
  prime_power_pocklington_fast w976P 257 w976Q 2 w976PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w976Window : intervalExcluded (w976N+1) w976U :=
  prime_power_adjacent_window w976P 256 w976Q w976N w976U 5 2
    w976PrimeP w976PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w976Complete : intervalExcluded 2 w976U :=
  intervalExcluded_join _ _ _ _ w975Complete w976Window (by decide +kernel)
theorem gap_at_least_three_w976 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w976U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w976Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w976PrimeQ
#print axioms w976Window
#print axioms gap_at_least_three_w976
end Erdos287
