module
public import W779
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w780P : Nat := 94401689429
def w780H : Nat := w780P^309
def w780N : Nat := 2*w780H
def w780Q : Nat := w780N+1
def w780U : Nat := 13590*(w780N/5000)
private theorem w780BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w780BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w780BasePrime827 : Nat.Prime 827 := by norm_num
private theorem w780BasePrime920561 : Nat.Prime 920561 := by norm_num
private theorem w780BasePrime94401689429 : Nat.Prime 94401689429 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(31,1),(827,1),(920561,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w780BasePrime2 | exact w780BasePrime31 | exact w780BasePrime827 | exact w780BasePrime920561
  · decide +kernel
theorem w780PrimeP : w780P.Prime := w780BasePrime94401689429
theorem w780PrimeQ : w780Q.Prime :=
  prime_power_pocklington_fast w780P 309 w780Q 2 w780PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w780Window : intervalExcluded (w780N+1) w780U :=
  prime_power_adjacent_window w780P 308 w780Q w780N w780U 5 2
    w780PrimeP w780PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w780Complete : intervalExcluded 2 w780U :=
  intervalExcluded_join _ _ _ _ w779Complete w780Window (by decide +kernel)
theorem gap_at_least_three_w780 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w780U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w780Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w780PrimeQ
#print axioms w780Window
#print axioms gap_at_least_three_w780
end Erdos287
