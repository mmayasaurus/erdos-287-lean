module
public import W1678
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1679P : Nat := 62308990698307
def w1679H : Nat := w1679P^258
def w1679N : Nat := 4*w1679H
def w1679Q : Nat := w1679N+1
def w1679U : Nat := 13590*(w1679N/5000)
private theorem w1679BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1679BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1679BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1679BasePrime71 : Nat.Prime 71 := by norm_num
private theorem w1679BasePrime31547 : Nat.Prime 31547 := by norm_num
private theorem w1679BasePrime421493 : Nat.Prime 421493 := by norm_num
private theorem w1679BasePrime62308990698307 : Nat.Prime 62308990698307 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(11,1),(71,1),(31547,1),(421493,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1679BasePrime2 | exact w1679BasePrime3 | exact w1679BasePrime11 | exact w1679BasePrime71 | exact w1679BasePrime31547 | exact w1679BasePrime421493
  · decide +kernel
theorem w1679PrimeP : w1679P.Prime := w1679BasePrime62308990698307
theorem w1679PrimeQ : w1679Q.Prime :=
  prime_power_pocklington_fast w1679P 258 w1679Q 2 w1679PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1679Window : intervalExcluded (w1679N+1) w1679U :=
  prime_power_adjacent_window w1679P 257 w1679Q w1679N w1679U 10 2
    w1679PrimeP w1679PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1679Complete : intervalExcluded 2 w1679U :=
  intervalExcluded_join _ _ _ _ w1678Complete w1679Window (by decide +kernel)
theorem gap_at_least_three_w1679 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1679U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1679Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1679PrimeQ
#print axioms w1679Window
#print axioms gap_at_least_three_w1679
end Erdos287
