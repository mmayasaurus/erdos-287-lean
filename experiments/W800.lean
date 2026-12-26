module
public import W799
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w800P : Nat := 89593817
def w800H : Nat := w800P^427
def w800N : Nat := 2*w800H
def w800Q : Nat := w800N+1
def w800U : Nat := 13590*(w800N/5000)
private theorem w800BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w800BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w800BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w800BasePrime45341 : Nat.Prime 45341 := by norm_num
private theorem w800BasePrime89593817 : Nat.Prime 89593817 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(13,1),(19,1),(45341,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w800BasePrime2 | exact w800BasePrime13 | exact w800BasePrime19 | exact w800BasePrime45341
  · decide +kernel
theorem w800PrimeP : w800P.Prime := w800BasePrime89593817
theorem w800PrimeQ : w800Q.Prime :=
  prime_power_pocklington_fast w800P 427 w800Q 2 w800PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w800Window : intervalExcluded (w800N+1) w800U :=
  prime_power_adjacent_window w800P 426 w800Q w800N w800U 5 2
    w800PrimeP w800PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w800Complete : intervalExcluded 2 w800U :=
  intervalExcluded_join _ _ _ _ w799Complete w800Window (by decide +kernel)
theorem gap_at_least_three_w800 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w800U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w800Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w800PrimeQ
#print axioms w800Window
#print axioms gap_at_least_three_w800
end Erdos287
