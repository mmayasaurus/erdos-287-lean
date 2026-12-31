module
public import W1403
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1404P : Nat := 77131297
def w1404H : Nat := w1404P^445
def w1404N : Nat := 6*w1404H
def w1404Q : Nat := w1404N+1
def w1404U : Nat := 13590*(w1404N/5000)
private theorem w1404BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1404BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1404BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1404BasePrime97 : Nat.Prime 97 := by norm_num
private theorem w1404BasePrime251 : Nat.Prime 251 := by norm_num
private theorem w1404BasePrime77131297 : Nat.Prime 77131297 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,5),(3,2),(11,1),(97,1),(251,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1404BasePrime2 | exact w1404BasePrime3 | exact w1404BasePrime11 | exact w1404BasePrime97 | exact w1404BasePrime251
  · decide +kernel
theorem w1404PrimeP : w1404P.Prime := w1404BasePrime77131297
theorem w1404PrimeQ : w1404Q.Prime :=
  prime_power_pocklington_fast w1404P 445 w1404Q 2 w1404PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1404Window : intervalExcluded (w1404N+1) w1404U :=
  prime_power_adjacent_window w1404P 444 w1404Q w1404N w1404U 16 2
    w1404PrimeP w1404PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1404Complete : intervalExcluded 2 w1404U :=
  intervalExcluded_join _ _ _ _ w1403Complete w1404Window (by decide +kernel)
theorem gap_at_least_three_w1404 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1404U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1404Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1404PrimeQ
#print axioms w1404Window
#print axioms gap_at_least_three_w1404
end Erdos287
