module
public import W1182
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1183P : Nat := 11471383349
def w1183H : Nat := w1183P^345
def w1183N : Nat := 2*w1183H
def w1183Q : Nat := w1183N+1
def w1183U : Nat := 13590*(w1183N/5000)
private theorem w1183BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1183BasePrime97 : Nat.Prime 97 := by norm_num
private theorem w1183BasePrime2659 : Nat.Prime 2659 := by norm_num
private theorem w1183BasePrime11119 : Nat.Prime 11119 := by norm_num
private theorem w1183BasePrime11471383349 : Nat.Prime 11471383349 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(97,1),(2659,1),(11119,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1183BasePrime2 | exact w1183BasePrime97 | exact w1183BasePrime2659 | exact w1183BasePrime11119
  · decide +kernel
theorem w1183PrimeP : w1183P.Prime := w1183BasePrime11471383349
theorem w1183PrimeQ : w1183Q.Prime :=
  prime_power_pocklington_fast w1183P 345 w1183Q 2 w1183PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1183Window : intervalExcluded (w1183N+1) w1183U :=
  prime_power_adjacent_window w1183P 344 w1183Q w1183N w1183U 5 2
    w1183PrimeP w1183PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1183Complete : intervalExcluded 2 w1183U :=
  intervalExcluded_join _ _ _ _ w1182Complete w1183Window (by decide +kernel)
theorem gap_at_least_three_w1183 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1183U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1183Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1183PrimeQ
#print axioms w1183Window
#print axioms gap_at_least_three_w1183
end Erdos287
