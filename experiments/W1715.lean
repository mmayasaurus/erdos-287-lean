module
public import W1714
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1715P : Nat := 21784782199
def w1715H : Nat := w1715P^345
def w1715N : Nat := 4*w1715H
def w1715Q : Nat := w1715N+1
def w1715U : Nat := 13590*(w1715N/5000)
private theorem w1715BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1715BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1715BasePrime20029 : Nat.Prime 20029 := by norm_num
private theorem w1715BasePrime181277 : Nat.Prime 181277 := by norm_num
private theorem w1715BasePrime21784782199 : Nat.Prime 21784782199 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,1),(20029,1),(181277,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1715BasePrime2 | exact w1715BasePrime3 | exact w1715BasePrime20029 | exact w1715BasePrime181277
  · decide +kernel
theorem w1715PrimeP : w1715P.Prime := w1715BasePrime21784782199
theorem w1715PrimeQ : w1715Q.Prime :=
  prime_power_pocklington_fast w1715P 345 w1715Q 2 w1715PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1715Window : intervalExcluded (w1715N+1) w1715U :=
  prime_power_adjacent_window w1715P 344 w1715Q w1715N w1715U 10 2
    w1715PrimeP w1715PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1715Complete : intervalExcluded 2 w1715U :=
  intervalExcluded_join _ _ _ _ w1714Complete w1715Window (by decide +kernel)
theorem gap_at_least_three_w1715 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1715U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1715Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1715PrimeQ
#print axioms w1715Window
#print axioms gap_at_least_three_w1715
end Erdos287
