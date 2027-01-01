module
public import W1519
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1520P : Nat := 77326295789947
def w1520H : Nat := w1520P^254
def w1520N : Nat := 10*w1520H
def w1520Q : Nat := w1520N+1
def w1520U : Nat := 13590*(w1520N/5000)
private theorem w1520BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1520BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1520BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1520BasePrime12739 : Nat.Prime 12739 := by norm_num
private theorem w1520BasePrime59 : Nat.Prime 59 := by norm_num
private theorem w1520BasePrime827 : Nat.Prime 827 := by norm_num
private theorem w1520BasePrime1481 : Nat.Prime 1481 := by norm_num
private theorem w1520BasePrime144524867 : Nat.Prime 144524867 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(59,1),(827,1),(1481,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1520BasePrime2 | exact w1520BasePrime59 | exact w1520BasePrime827 | exact w1520BasePrime1481
  · decide +kernel
private theorem w1520BasePrime77326295789947 : Nat.Prime 77326295789947 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(7,1),(12739,1),(144524867,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1520BasePrime2 | exact w1520BasePrime3 | exact w1520BasePrime7 | exact w1520BasePrime12739 | exact w1520BasePrime144524867
  · decide +kernel
theorem w1520PrimeP : w1520P.Prime := w1520BasePrime77326295789947
theorem w1520PrimeQ : w1520Q.Prime :=
  prime_power_pocklington_fast w1520P 254 w1520Q 2 w1520PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1520Window : intervalExcluded (w1520N+1) w1520U :=
  prime_power_adjacent_window w1520P 253 w1520Q w1520N w1520U 27 2
    w1520PrimeP w1520PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1520Complete : intervalExcluded 2 w1520U :=
  intervalExcluded_join _ _ _ _ w1519Complete w1520Window (by decide +kernel)
theorem gap_at_least_three_w1520 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1520U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1520Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1520PrimeQ
#print axioms w1520Window
#print axioms gap_at_least_three_w1520
end Erdos287
