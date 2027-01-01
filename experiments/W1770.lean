module
public import W1769
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1770P : Nat := 1101216984943
def w1770H : Nat := w1770P^297
def w1770N : Nat := 10*w1770H
def w1770Q : Nat := w1770N+1
def w1770U : Nat := 13590*(w1770N/5000)
private theorem w1770BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1770BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1770BasePrime7243 : Nat.Prime 7243 := by norm_num
private theorem w1770BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1770BasePrime113 : Nat.Prime 113 := by norm_num
private theorem w1770BasePrime10193 : Nat.Prime 10193 := by norm_num
private theorem w1770BasePrime25339799 : Nat.Prime 25339799 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(11,1),(113,1),(10193,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1770BasePrime2 | exact w1770BasePrime11 | exact w1770BasePrime113 | exact w1770BasePrime10193
  · decide +kernel
private theorem w1770BasePrime1101216984943 : Nat.Prime 1101216984943 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,1),(7243,1),(25339799,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1770BasePrime2 | exact w1770BasePrime3 | exact w1770BasePrime7243 | exact w1770BasePrime25339799
  · decide +kernel
theorem w1770PrimeP : w1770P.Prime := w1770BasePrime1101216984943
theorem w1770PrimeQ : w1770Q.Prime :=
  prime_power_pocklington_fast w1770P 297 w1770Q 2 w1770PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1770Window : intervalExcluded (w1770N+1) w1770U :=
  prime_power_adjacent_window w1770P 296 w1770Q w1770N w1770U 27 2
    w1770PrimeP w1770PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1770Complete : intervalExcluded 2 w1770U :=
  intervalExcluded_join _ _ _ _ w1769Complete w1770Window (by decide +kernel)
theorem gap_at_least_three_w1770 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1770U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1770Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1770PrimeQ
#print axioms w1770Window
#print axioms gap_at_least_three_w1770
end Erdos287
