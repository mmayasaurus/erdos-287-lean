module
public import W993
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w994P : Nat := 63451967
def w994H : Nat := w994P^440
def w994N : Nat := 6*w994H
def w994Q : Nat := w994N+1
def w994U : Nat := 13590*(w994N/5000)
private theorem w994BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w994BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w994BasePrime857459 : Nat.Prime 857459 := by norm_num
private theorem w994BasePrime63451967 : Nat.Prime 63451967 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(37,1),(857459,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w994BasePrime2 | exact w994BasePrime37 | exact w994BasePrime857459
  · decide +kernel
theorem w994PrimeP : w994P.Prime := w994BasePrime63451967
theorem w994PrimeQ : w994Q.Prime :=
  prime_power_pocklington_fast w994P 440 w994Q 2 w994PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w994Window : intervalExcluded (w994N+1) w994U :=
  prime_power_adjacent_window w994P 439 w994Q w994N w994U 16 2
    w994PrimeP w994PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w994Complete : intervalExcluded 2 w994U :=
  intervalExcluded_join _ _ _ _ w993Complete w994Window (by decide +kernel)
theorem gap_at_least_three_w994 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w994U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w994Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w994PrimeQ
#print axioms w994Window
#print axioms gap_at_least_three_w994
end Erdos287
