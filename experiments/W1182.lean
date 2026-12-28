module
public import W1181
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1182P : Nat := 3060287
def w1182H : Nat := w1182P^535
def w1182N : Nat := 6*w1182H
def w1182Q : Nat := w1182N+1
def w1182U : Nat := 13590*(w1182N/5000)
private theorem w1182BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1182BasePrime109 : Nat.Prime 109 := by norm_num
private theorem w1182BasePrime7019 : Nat.Prime 7019 := by norm_num
private theorem w1182BasePrime1530143 : Nat.Prime 1530143 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,1),(109,1),(7019,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1182BasePrime2 | exact w1182BasePrime109 | exact w1182BasePrime7019
  · decide +kernel
private theorem w1182BasePrime3060287 : Nat.Prime 3060287 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(1530143,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1182BasePrime2 | exact w1182BasePrime1530143
  · decide +kernel
theorem w1182PrimeP : w1182P.Prime := w1182BasePrime3060287
theorem w1182PrimeQ : w1182Q.Prime :=
  prime_power_pocklington_fast w1182P 535 w1182Q 2 w1182PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1182Window : intervalExcluded (w1182N+1) w1182U :=
  prime_power_adjacent_window w1182P 534 w1182Q w1182N w1182U 16 2
    w1182PrimeP w1182PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1182Complete : intervalExcluded 2 w1182U :=
  intervalExcluded_join _ _ _ _ w1181Complete w1182Window (by decide +kernel)
theorem gap_at_least_three_w1182 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1182U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1182Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1182PrimeQ
#print axioms w1182Window
#print axioms gap_at_least_three_w1182
end Erdos287
