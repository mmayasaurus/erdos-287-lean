module
public import W612
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w613P : Nat := 149909891
def w613H : Nat := w613P^411
def w613N : Nat := 6*w613H
def w613Q : Nat := w613N+1
def w613U : Nat := 13590*(w613N/5000)
private theorem w613BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w613BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w613BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w613BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w613BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w613BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w613BasePrime1153153 : Nat.Prime 1153153 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=15) (factorization:=[(2,7),(3,2),(7,1),(11,1),(13,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w613BasePrime2 | exact w613BasePrime3 | exact w613BasePrime7 | exact w613BasePrime11 | exact w613BasePrime13
  · decide +kernel
private theorem w613BasePrime149909891 : Nat.Prime 149909891 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(5,1),(13,1),(1153153,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w613BasePrime2 | exact w613BasePrime5 | exact w613BasePrime13 | exact w613BasePrime1153153
  · decide +kernel
theorem w613PrimeP : w613P.Prime := w613BasePrime149909891
theorem w613PrimeQ : w613Q.Prime :=
  prime_power_pocklington_fast w613P 411 w613Q 2 w613PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w613Window : intervalExcluded (w613N+1) w613U :=
  prime_power_adjacent_window w613P 410 w613Q w613N w613U 16 2
    w613PrimeP w613PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w613Complete : intervalExcluded 2 w613U :=
  intervalExcluded_join _ _ _ _ w612Complete w613Window (by decide +kernel)
theorem gap_at_least_three_w613 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w613U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w613Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w613PrimeQ
#print axioms w613Window
#print axioms gap_at_least_three_w613
end Erdos287
