module
public import W1524
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1525P : Nat := 11047921
def w1525H : Nat := w1525P^501
def w1525N : Nat := 6*w1525H
def w1525Q : Nat := w1525N+1
def w1525U : Nat := 13590*(w1525N/5000)
private theorem w1525BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1525BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1525BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1525BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1525BasePrime3541 : Nat.Prime 3541 := by norm_num
private theorem w1525BasePrime11047921 : Nat.Prime 11047921 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=21) (factorization:=[(2,4),(3,1),(5,1),(13,1),(3541,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1525BasePrime2 | exact w1525BasePrime3 | exact w1525BasePrime5 | exact w1525BasePrime13 | exact w1525BasePrime3541
  · decide +kernel
theorem w1525PrimeP : w1525P.Prime := w1525BasePrime11047921
theorem w1525PrimeQ : w1525Q.Prime :=
  prime_power_pocklington_fast w1525P 501 w1525Q 2 w1525PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1525Window : intervalExcluded (w1525N+1) w1525U :=
  prime_power_adjacent_window w1525P 500 w1525Q w1525N w1525U 16 2
    w1525PrimeP w1525PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1525Complete : intervalExcluded 2 w1525U :=
  intervalExcluded_join _ _ _ _ w1524Complete w1525Window (by decide +kernel)
theorem gap_at_least_three_w1525 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1525U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1525Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1525PrimeQ
#print axioms w1525Window
#print axioms gap_at_least_three_w1525
end Erdos287
