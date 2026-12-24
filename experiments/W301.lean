module
public import W300
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w301P : Nat := 26576668819
def w301H : Nat := w301P^317
def w301N : Nat := 2*w301H
def w301Q : Nat := w301N-1
def w301U : Nat := 13590*(w301Q/5000)
private theorem w301BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w301BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w301BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w301BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w301BasePrime26713 : Nat.Prime 26713 := by norm_num
private theorem w301BasePrime2243893 : Nat.Prime 2243893 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,2),(3,1),(7,1),(26713,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w301BasePrime2 | exact w301BasePrime3 | exact w301BasePrime7 | exact w301BasePrime26713
  · decide +kernel
private theorem w301BasePrime210925943 : Nat.Prime 210925943 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(47,1),(2243893,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w301BasePrime2 | exact w301BasePrime47 | exact w301BasePrime2243893
  · decide +kernel
private theorem w301BasePrime26576668819 : Nat.Prime 26576668819 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(3,2),(7,1),(210925943,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w301BasePrime2 | exact w301BasePrime3 | exact w301BasePrime7 | exact w301BasePrime210925943
  · decide +kernel
theorem w301PrimeP : w301P.Prime := w301BasePrime26576668819
theorem w301PrimeQ : w301Q.Prime :=
  companion_pair_pocklington w301P 317 w301Q w301N 3 10980 w301PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w301Window : intervalExcluded (w301Q+1) w301U :=
  prime_power_adjacent_window_both w301Q 0 w301P 316 w301Q w301U 2 5
    w301PrimeQ w301PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w301Complete : intervalExcluded 2 w301U :=
  intervalExcluded_join _ _ _ _ w300Complete w301Window (by decide +kernel)
theorem gap_at_least_three_w301 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w301U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w301Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w301PrimeQ
#print axioms w301Window
#print axioms gap_at_least_three_w301
end Erdos287
