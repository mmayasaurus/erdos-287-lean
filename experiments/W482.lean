module
public import W481
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w482P : Nat := 15043241
def w482H : Nat := w482P^465
def w482N : Nat := 2*w482H
def w482Q : Nat := w482N+1
def w482U : Nat := 13590*(w482N/5000)
private theorem w482BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w482BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w482BasePrime376081 : Nat.Prime 376081 := by norm_num
private theorem w482BasePrime15043241 : Nat.Prime 15043241 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(5,1),(376081,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w482BasePrime2 | exact w482BasePrime5 | exact w482BasePrime376081
  · decide +kernel
theorem w482PrimeP : w482P.Prime := w482BasePrime15043241
theorem w482PrimeQ : w482Q.Prime :=
  prime_power_pocklington_fast w482P 465 w482Q 2 w482PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w482Window : intervalExcluded (w482N+1) w482U :=
  prime_power_adjacent_window w482P 464 w482Q w482N w482U 5 2
    w482PrimeP w482PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w482Complete : intervalExcluded 2 w482U :=
  intervalExcluded_join _ _ _ _ w481Complete w482Window (by decide +kernel)
theorem gap_at_least_three_w482 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w482U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w482Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w482PrimeQ
#print axioms w482Window
#print axioms gap_at_least_three_w482
end Erdos287
