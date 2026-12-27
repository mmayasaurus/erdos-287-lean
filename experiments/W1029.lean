module
public import W1028
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1029P : Nat := 24251523284291
def w1029H : Nat := w1029P^257
def w1029N : Nat := 6*w1029H
def w1029Q : Nat := w1029N+1
def w1029U : Nat := 13590*(w1029N/5000)
private theorem w1029BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1029BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1029BasePrime73 : Nat.Prime 73 := by norm_num
private theorem w1029BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1029BasePrime36389 : Nat.Prime 36389 := by norm_num
private theorem w1029BasePrime76079 : Nat.Prime 76079 := by norm_num
private theorem w1029BasePrime33221264773 : Nat.Prime 33221264773 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,1),(36389,1),(76079,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1029BasePrime2 | exact w1029BasePrime3 | exact w1029BasePrime36389 | exact w1029BasePrime76079
  · decide +kernel
private theorem w1029BasePrime24251523284291 : Nat.Prime 24251523284291 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(73,1),(33221264773,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1029BasePrime2 | exact w1029BasePrime5 | exact w1029BasePrime73 | exact w1029BasePrime33221264773
  · decide +kernel
theorem w1029PrimeP : w1029P.Prime := w1029BasePrime24251523284291
theorem w1029PrimeQ : w1029Q.Prime :=
  prime_power_pocklington_fast w1029P 257 w1029Q 2 w1029PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1029Window : intervalExcluded (w1029N+1) w1029U :=
  prime_power_adjacent_window w1029P 256 w1029Q w1029N w1029U 16 2
    w1029PrimeP w1029PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1029Complete : intervalExcluded 2 w1029U :=
  intervalExcluded_join _ _ _ _ w1028Complete w1029Window (by decide +kernel)
theorem gap_at_least_three_w1029 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1029U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1029Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1029PrimeQ
#print axioms w1029Window
#print axioms gap_at_least_three_w1029
end Erdos287
