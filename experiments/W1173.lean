module
public import W1172
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1173P : Nat := 22253191
def w1173H : Nat := w1173P^472
def w1173N : Nat := 6*w1173H
def w1173Q : Nat := w1173N+1
def w1173U : Nat := 13590*(w1173N/5000)
private theorem w1173BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1173BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1173BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1173BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1173BasePrime32251 : Nat.Prime 32251 := by norm_num
private theorem w1173BasePrime22253191 : Nat.Prime 22253191 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(3,1),(5,1),(23,1),(32251,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1173BasePrime2 | exact w1173BasePrime3 | exact w1173BasePrime5 | exact w1173BasePrime23 | exact w1173BasePrime32251
  · decide +kernel
theorem w1173PrimeP : w1173P.Prime := w1173BasePrime22253191
theorem w1173PrimeQ : w1173Q.Prime :=
  prime_power_pocklington_fast w1173P 472 w1173Q 2 w1173PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1173Window : intervalExcluded (w1173N+1) w1173U :=
  prime_power_adjacent_window w1173P 471 w1173Q w1173N w1173U 16 2
    w1173PrimeP w1173PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1173Complete : intervalExcluded 2 w1173U :=
  intervalExcluded_join _ _ _ _ w1172Complete w1173Window (by decide +kernel)
theorem gap_at_least_three_w1173 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1173U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1173Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1173PrimeQ
#print axioms w1173Window
#print axioms gap_at_least_three_w1173
end Erdos287
