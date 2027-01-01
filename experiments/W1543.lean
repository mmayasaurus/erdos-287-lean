module
public import W1542
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1543P : Nat := 5515333
def w1543H : Nat := w1543P^524
def w1543N : Nat := 6*w1543H
def w1543Q : Nat := w1543N+1
def w1543U : Nat := 13590*(w1543N/5000)
private theorem w1543BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1543BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1543BasePrime459611 : Nat.Prime 459611 := by norm_num
private theorem w1543BasePrime5515333 : Nat.Prime 5515333 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(459611,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1543BasePrime2 | exact w1543BasePrime3 | exact w1543BasePrime459611
  · decide +kernel
theorem w1543PrimeP : w1543P.Prime := w1543BasePrime5515333
theorem w1543PrimeQ : w1543Q.Prime :=
  prime_power_pocklington_fast w1543P 524 w1543Q 2 w1543PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1543Window : intervalExcluded (w1543N+1) w1543U :=
  prime_power_adjacent_window w1543P 523 w1543Q w1543N w1543U 16 2
    w1543PrimeP w1543PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1543Complete : intervalExcluded 2 w1543U :=
  intervalExcluded_join _ _ _ _ w1542Complete w1543Window (by decide +kernel)
theorem gap_at_least_three_w1543 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1543U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1543Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1543PrimeQ
#print axioms w1543Window
#print axioms gap_at_least_three_w1543
end Erdos287
