module
public import W1424
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1425P : Nat := 112797381125773
def w1425H : Nat := w1425P^250
def w1425N : Nat := 4*w1425H
def w1425Q : Nat := w1425N+1
def w1425U : Nat := 13590*(w1425N/5000)
private theorem w1425BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1425BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1425BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1425BasePrime617 : Nat.Prime 617 := by norm_num
private theorem w1425BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1425BasePrime42649 : Nat.Prime 42649 := by norm_num
private theorem w1425BasePrime2985431 : Nat.Prime 2985431 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(5,1),(7,1),(42649,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1425BasePrime2 | exact w1425BasePrime5 | exact w1425BasePrime7 | exact w1425BasePrime42649
  · decide +kernel
private theorem w1425BasePrime112797381125773 : Nat.Prime 112797381125773 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,2),(3,7),(7,1),(617,1),(2985431,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1425BasePrime2 | exact w1425BasePrime3 | exact w1425BasePrime7 | exact w1425BasePrime617 | exact w1425BasePrime2985431
  · decide +kernel
theorem w1425PrimeP : w1425P.Prime := w1425BasePrime112797381125773
theorem w1425PrimeQ : w1425Q.Prime :=
  prime_power_pocklington_fast w1425P 250 w1425Q 2 w1425PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1425Window : intervalExcluded (w1425N+1) w1425U :=
  prime_power_adjacent_window w1425P 249 w1425Q w1425N w1425U 10 2
    w1425PrimeP w1425PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1425Complete : intervalExcluded 2 w1425U :=
  intervalExcluded_join _ _ _ _ w1424Complete w1425Window (by decide +kernel)
theorem gap_at_least_three_w1425 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1425U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1425Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1425PrimeQ
#print axioms w1425Window
#print axioms gap_at_least_three_w1425
end Erdos287
