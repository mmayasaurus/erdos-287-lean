module
public import W229
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w230P : Nat := 2664127331
def w230H : Nat := w230P^349
def w230N : Nat := 6*w230H
def w230Q : Nat := w230N+1
def w230U : Nat := 13590*(w230N/5000)
private theorem w230BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w230BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w230BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w230BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w230BasePrime71 : Nat.Prime 71 := by norm_num
private theorem w230BasePrime6653 : Nat.Prime 6653 := by norm_num
private theorem w230BasePrime266412733 : Nat.Prime 266412733 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(47,1),(71,1),(6653,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w230BasePrime2 | exact w230BasePrime3 | exact w230BasePrime47 | exact w230BasePrime71 | exact w230BasePrime6653
  · decide +kernel
private theorem w230BasePrime2664127331 : Nat.Prime 2664127331 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(266412733,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w230BasePrime2 | exact w230BasePrime5 | exact w230BasePrime266412733
  · decide +kernel
theorem w230PrimeP : w230P.Prime := w230BasePrime2664127331
theorem w230PrimeQ : w230Q.Prime :=
  prime_power_pocklington_fast w230P 349 w230Q 2 w230PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w230Window : intervalExcluded (w230N+1) w230U :=
  prime_power_adjacent_window w230P 348 w230Q w230N w230U 16 2
    w230PrimeP w230PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w230Complete : intervalExcluded 2 w230U :=
  intervalExcluded_join _ _ _ _ w229Complete w230Window (by decide +kernel)
theorem gap_at_least_three_w230 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w230U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w230Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w230PrimeQ
#print axioms w230Window
#print axioms gap_at_least_three_w230
end Erdos287
