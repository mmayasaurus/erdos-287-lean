module
public import W1068
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1069P : Nat := 9828945733
def w1069H : Nat := w1069P^345
def w1069N : Nat := 6*w1069H
def w1069Q : Nat := w1069N+1
def w1069U : Nat := 13590*(w1069N/5000)
private theorem w1069BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1069BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1069BasePrime661 : Nat.Prime 661 := by norm_num
private theorem w1069BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1069BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1069BasePrime751 : Nat.Prime 751 := by norm_num
private theorem w1069BasePrime1239151 : Nat.Prime 1239151 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,1),(5,2),(11,1),(751,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1069BasePrime2 | exact w1069BasePrime3 | exact w1069BasePrime5 | exact w1069BasePrime11 | exact w1069BasePrime751
  · decide +kernel
private theorem w1069BasePrime9828945733 : Nat.Prime 9828945733 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(661,1),(1239151,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1069BasePrime2 | exact w1069BasePrime3 | exact w1069BasePrime661 | exact w1069BasePrime1239151
  · decide +kernel
theorem w1069PrimeP : w1069P.Prime := w1069BasePrime9828945733
theorem w1069PrimeQ : w1069Q.Prime :=
  prime_power_pocklington_fast w1069P 345 w1069Q 2 w1069PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1069Window : intervalExcluded (w1069N+1) w1069U :=
  prime_power_adjacent_window w1069P 344 w1069Q w1069N w1069U 16 2
    w1069PrimeP w1069PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1069Complete : intervalExcluded 2 w1069U :=
  intervalExcluded_join _ _ _ _ w1068Complete w1069Window (by decide +kernel)
theorem gap_at_least_three_w1069 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1069U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1069Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1069PrimeQ
#print axioms w1069Window
#print axioms gap_at_least_three_w1069
end Erdos287
