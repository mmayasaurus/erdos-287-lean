module
public import W1723
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1724P : Nat := 5908423
def w1724H : Nat := w1724P^527
def w1724N : Nat := 6*w1724H
def w1724Q : Nat := w1724N+1
def w1724U : Nat := 13590*(w1724N/5000)
private theorem w1724BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1724BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1724BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1724BasePrime211 : Nat.Prime 211 := by norm_num
private theorem w1724BasePrime359 : Nat.Prime 359 := by norm_num
private theorem w1724BasePrime5908423 : Nat.Prime 5908423 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(13,1),(211,1),(359,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1724BasePrime2 | exact w1724BasePrime3 | exact w1724BasePrime13 | exact w1724BasePrime211 | exact w1724BasePrime359
  · decide +kernel
theorem w1724PrimeP : w1724P.Prime := w1724BasePrime5908423
theorem w1724PrimeQ : w1724Q.Prime :=
  prime_power_pocklington_fast w1724P 527 w1724Q 2 w1724PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1724Window : intervalExcluded (w1724N+1) w1724U :=
  prime_power_adjacent_window w1724P 526 w1724Q w1724N w1724U 16 2
    w1724PrimeP w1724PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1724Complete : intervalExcluded 2 w1724U :=
  intervalExcluded_join _ _ _ _ w1723Complete w1724Window (by decide +kernel)
theorem gap_at_least_three_w1724 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1724U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1724Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1724PrimeQ
#print axioms w1724Window
#print axioms gap_at_least_three_w1724
end Erdos287
