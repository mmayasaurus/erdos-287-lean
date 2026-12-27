module
public import W929
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w930P : Nat := 15401627
def w930H : Nat := w930P^476
def w930N : Nat := 6*w930H
def w930Q : Nat := w930N+1
def w930U : Nat := 13590*(w930N/5000)
private theorem w930BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w930BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w930BasePrime452989 : Nat.Prime 452989 := by norm_num
private theorem w930BasePrime15401627 : Nat.Prime 15401627 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(17,1),(452989,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w930BasePrime2 | exact w930BasePrime17 | exact w930BasePrime452989
  · decide +kernel
theorem w930PrimeP : w930P.Prime := w930BasePrime15401627
theorem w930PrimeQ : w930Q.Prime :=
  prime_power_pocklington_fast w930P 476 w930Q 2 w930PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w930Window : intervalExcluded (w930N+1) w930U :=
  prime_power_adjacent_window w930P 475 w930Q w930N w930U 16 2
    w930PrimeP w930PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w930Complete : intervalExcluded 2 w930U :=
  intervalExcluded_join _ _ _ _ w929Complete w930Window (by decide +kernel)
theorem gap_at_least_three_w930 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w930U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w930Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w930PrimeQ
#print axioms w930Window
#print axioms gap_at_least_three_w930
end Erdos287
