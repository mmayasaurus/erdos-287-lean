module
public import W232
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w233P : Nat := 287305591
def w233H : Nat := w233P^389
def w233N : Nat := 6*w233H
def w233Q : Nat := w233N+1
def w233U : Nat := 13590*(w233N/5000)
private theorem w233BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w233BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w233BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w233BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w233BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w233BasePrime193 : Nat.Prime 193 := by norm_num
private theorem w233BasePrime347 : Nat.Prime 347 := by norm_num
private theorem w233BasePrime287305591 : Nat.Prime 287305591 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,1),(5,1),(11,1),(13,1),(193,1),(347,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w233BasePrime2 | exact w233BasePrime3 | exact w233BasePrime5 | exact w233BasePrime11 | exact w233BasePrime13 | exact w233BasePrime193 | exact w233BasePrime347
  · decide +kernel
theorem w233PrimeP : w233P.Prime := w233BasePrime287305591
theorem w233PrimeQ : w233Q.Prime :=
  prime_power_pocklington_fast w233P 389 w233Q 2 w233PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w233Window : intervalExcluded (w233N+1) w233U :=
  prime_power_adjacent_window w233P 388 w233Q w233N w233U 16 2
    w233PrimeP w233PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w233Complete : intervalExcluded 2 w233U :=
  intervalExcluded_join _ _ _ _ w232Complete w233Window (by decide +kernel)
theorem gap_at_least_three_w233 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w233U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w233Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w233PrimeQ
#print axioms w233Window
#print axioms gap_at_least_three_w233
end Erdos287
