module
public import W1467
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1468P : Nat := 145751737
def w1468H : Nat := w1468P^431
def w1468N : Nat := 4*w1468H
def w1468Q : Nat := w1468N+1
def w1468U : Nat := 13590*(w1468N/5000)
private theorem w1468BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1468BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1468BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1468BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1468BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1468BasePrime1069 : Nat.Prime 1069 := by norm_num
private theorem w1468BasePrime145751737 : Nat.Prime 145751737 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,1),(13,1),(19,1),(23,1),(1069,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1468BasePrime2 | exact w1468BasePrime3 | exact w1468BasePrime13 | exact w1468BasePrime19 | exact w1468BasePrime23 | exact w1468BasePrime1069
  · decide +kernel
theorem w1468PrimeP : w1468P.Prime := w1468BasePrime145751737
theorem w1468PrimeQ : w1468Q.Prime :=
  prime_power_pocklington_fast w1468P 431 w1468Q 2 w1468PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1468Window : intervalExcluded (w1468N+1) w1468U :=
  prime_power_adjacent_window w1468P 430 w1468Q w1468N w1468U 10 2
    w1468PrimeP w1468PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1468Complete : intervalExcluded 2 w1468U :=
  intervalExcluded_join _ _ _ _ w1467Complete w1468Window (by decide +kernel)
theorem gap_at_least_three_w1468 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1468U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1468Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1468PrimeQ
#print axioms w1468Window
#print axioms gap_at_least_three_w1468
end Erdos287
