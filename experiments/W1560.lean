module
public import W1559
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1560P : Nat := 65172863461
def w1560H : Nat := w1560P^327
def w1560N : Nat := 6*w1560H
def w1560Q : Nat := w1560N+1
def w1560U : Nat := 13590*(w1560N/5000)
private theorem w1560BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1560BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1560BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1560BasePrime157 : Nat.Prime 157 := by norm_num
private theorem w1560BasePrime619 : Nat.Prime 619 := by norm_num
private theorem w1560BasePrime11177 : Nat.Prime 11177 := by norm_num
private theorem w1560BasePrime65172863461 : Nat.Prime 65172863461 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(5,1),(157,1),(619,1),(11177,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1560BasePrime2 | exact w1560BasePrime3 | exact w1560BasePrime5 | exact w1560BasePrime157 | exact w1560BasePrime619 | exact w1560BasePrime11177
  · decide +kernel
theorem w1560PrimeP : w1560P.Prime := w1560BasePrime65172863461
theorem w1560PrimeQ : w1560Q.Prime :=
  prime_power_pocklington_fast w1560P 327 w1560Q 2 w1560PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1560Window : intervalExcluded (w1560N+1) w1560U :=
  prime_power_adjacent_window w1560P 326 w1560Q w1560N w1560U 16 2
    w1560PrimeP w1560PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1560Complete : intervalExcluded 2 w1560U :=
  intervalExcluded_join _ _ _ _ w1559Complete w1560Window (by decide +kernel)
theorem gap_at_least_three_w1560 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1560U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1560Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1560PrimeQ
#print axioms w1560Window
#print axioms gap_at_least_three_w1560
end Erdos287
