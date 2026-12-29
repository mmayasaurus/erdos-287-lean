module
public import W1282
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1283P : Nat := 6059909
def w1283H : Nat := w1283P^514
def w1283N : Nat := 6*w1283H
def w1283Q : Nat := w1283N+1
def w1283U : Nat := 13590*(w1283N/5000)
private theorem w1283BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1283BasePrime743 : Nat.Prime 743 := by norm_num
private theorem w1283BasePrime2039 : Nat.Prime 2039 := by norm_num
private theorem w1283BasePrime6059909 : Nat.Prime 6059909 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(743,1),(2039,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1283BasePrime2 | exact w1283BasePrime743 | exact w1283BasePrime2039
  · decide +kernel
theorem w1283PrimeP : w1283P.Prime := w1283BasePrime6059909
theorem w1283PrimeQ : w1283Q.Prime :=
  prime_power_pocklington_fast w1283P 514 w1283Q 2 w1283PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1283Window : intervalExcluded (w1283N+1) w1283U :=
  prime_power_adjacent_window w1283P 513 w1283Q w1283N w1283U 16 2
    w1283PrimeP w1283PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1283Complete : intervalExcluded 2 w1283U :=
  intervalExcluded_join _ _ _ _ w1282Complete w1283Window (by decide +kernel)
theorem gap_at_least_three_w1283 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1283U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1283Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1283PrimeQ
#print axioms w1283Window
#print axioms gap_at_least_three_w1283
end Erdos287
