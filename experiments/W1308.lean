module
public import W1307
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1308P : Nat := 22269787
def w1308H : Nat := w1308P^475
def w1308N : Nat := 4*w1308H
def w1308Q : Nat := w1308N+1
def w1308U : Nat := 13590*(w1308N/5000)
private theorem w1308BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1308BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1308BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1308BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1308BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1308BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w1308BasePrime59 : Nat.Prime 59 := by norm_num
private theorem w1308BasePrime22269787 : Nat.Prime 22269787 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(7,1),(11,1),(19,1),(43,1),(59,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1308BasePrime2 | exact w1308BasePrime3 | exact w1308BasePrime7 | exact w1308BasePrime11 | exact w1308BasePrime19 | exact w1308BasePrime43 | exact w1308BasePrime59
  · decide +kernel
theorem w1308PrimeP : w1308P.Prime := w1308BasePrime22269787
theorem w1308PrimeQ : w1308Q.Prime :=
  prime_power_pocklington_fast w1308P 475 w1308Q 2 w1308PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1308Window : intervalExcluded (w1308N+1) w1308U :=
  prime_power_adjacent_window w1308P 474 w1308Q w1308N w1308U 10 2
    w1308PrimeP w1308PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1308Complete : intervalExcluded 2 w1308U :=
  intervalExcluded_join _ _ _ _ w1307Complete w1308Window (by decide +kernel)
theorem gap_at_least_three_w1308 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1308U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1308Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1308PrimeQ
#print axioms w1308Window
#print axioms gap_at_least_three_w1308
end Erdos287
