module
public import W880
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w881P : Nat := 585851843
def w881H : Nat := w881P^389
def w881N : Nat := 2*w881H
def w881Q : Nat := w881N+1
def w881U : Nat := 13590*(w881N/5000)
private theorem w881BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w881BasePrime281 : Nat.Prime 281 := by norm_num
private theorem w881BasePrime1021 : Nat.Prime 1021 := by norm_num
private theorem w881BasePrime585851843 : Nat.Prime 585851843 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(281,1),(1021,2)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w881BasePrime2 | exact w881BasePrime281 | exact w881BasePrime1021
  · decide +kernel
theorem w881PrimeP : w881P.Prime := w881BasePrime585851843
theorem w881PrimeQ : w881Q.Prime :=
  prime_power_pocklington_fast w881P 389 w881Q 2 w881PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w881Window : intervalExcluded (w881N+1) w881U :=
  prime_power_adjacent_window w881P 388 w881Q w881N w881U 5 2
    w881PrimeP w881PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w881Complete : intervalExcluded 2 w881U :=
  intervalExcluded_join _ _ _ _ w880Complete w881Window (by decide +kernel)
theorem gap_at_least_three_w881 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w881U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w881Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w881PrimeQ
#print axioms w881Window
#print axioms gap_at_least_three_w881
end Erdos287
