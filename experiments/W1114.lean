module
public import W1113
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1114P : Nat := 11329403
def w1114H : Nat := w1114P^490
def w1114N : Nat := 4*w1114H
def w1114Q : Nat := w1114N+1
def w1114U : Nat := 13590*(w1114N/5000)
private theorem w1114BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1114BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1114BasePrime809243 : Nat.Prime 809243 := by norm_num
private theorem w1114BasePrime11329403 : Nat.Prime 11329403 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(7,1),(809243,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1114BasePrime2 | exact w1114BasePrime7 | exact w1114BasePrime809243
  · decide +kernel
theorem w1114PrimeP : w1114P.Prime := w1114BasePrime11329403
theorem w1114PrimeQ : w1114Q.Prime :=
  prime_power_pocklington_fast w1114P 490 w1114Q 2 w1114PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1114Window : intervalExcluded (w1114N+1) w1114U :=
  prime_power_adjacent_window w1114P 489 w1114Q w1114N w1114U 10 2
    w1114PrimeP w1114PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1114Complete : intervalExcluded 2 w1114U :=
  intervalExcluded_join _ _ _ _ w1113Complete w1114Window (by decide +kernel)
theorem gap_at_least_three_w1114 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1114U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1114Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1114PrimeQ
#print axioms w1114Window
#print axioms gap_at_least_three_w1114
end Erdos287
