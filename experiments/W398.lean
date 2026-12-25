module
public import W397
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w398P : Nat := 24199312021
def w398H : Nat := w398P^320
def w398N : Nat := 6*w398H
def w398Q : Nat := w398N+1
def w398U : Nat := 13590*(w398N/5000)
private theorem w398BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w398BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w398BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w398BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w398BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w398BasePrime167 : Nat.Prime 167 := by norm_num
private theorem w398BasePrime5021 : Nat.Prime 5021 := by norm_num
private theorem w398BasePrime24199312021 : Nat.Prime 24199312021 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,2),(3,1),(5,1),(13,1),(37,1),(167,1),(5021,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w398BasePrime2 | exact w398BasePrime3 | exact w398BasePrime5 | exact w398BasePrime13 | exact w398BasePrime37 | exact w398BasePrime167 | exact w398BasePrime5021
  · decide +kernel
theorem w398PrimeP : w398P.Prime := w398BasePrime24199312021
theorem w398PrimeQ : w398Q.Prime :=
  prime_power_pocklington_fast w398P 320 w398Q 2 w398PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w398Window : intervalExcluded (w398N+1) w398U :=
  prime_power_adjacent_window w398P 319 w398Q w398N w398U 16 2
    w398PrimeP w398PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w398Complete : intervalExcluded 2 w398U :=
  intervalExcluded_join _ _ _ _ w397Complete w398Window (by decide +kernel)
theorem gap_at_least_three_w398 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w398U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w398Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w398PrimeQ
#print axioms w398Window
#print axioms gap_at_least_three_w398
end Erdos287
