module
public import W344
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w345P : Nat := 8833933
def w345H : Nat := w345P^477
def w345N : Nat := 4*w345H
def w345Q : Nat := w345N+1
def w345U : Nat := 13590*(w345N/5000)
private theorem w345BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w345BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w345BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w345BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w345BasePrime227 : Nat.Prime 227 := by norm_num
private theorem w345BasePrime8833933 : Nat.Prime 8833933 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,2),(3,2),(23,1),(47,1),(227,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w345BasePrime2 | exact w345BasePrime3 | exact w345BasePrime23 | exact w345BasePrime47 | exact w345BasePrime227
  · decide +kernel
theorem w345PrimeP : w345P.Prime := w345BasePrime8833933
theorem w345PrimeQ : w345Q.Prime :=
  prime_power_pocklington_fast w345P 477 w345Q 2 w345PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w345Window : intervalExcluded (w345N+1) w345U :=
  prime_power_adjacent_window w345P 476 w345Q w345N w345U 10 2
    w345PrimeP w345PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w345Complete : intervalExcluded 2 w345U :=
  intervalExcluded_join _ _ _ _ w344Complete w345Window (by decide +kernel)
theorem gap_at_least_three_w345 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w345U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w345Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w345PrimeQ
#print axioms w345Window
#print axioms gap_at_least_three_w345
end Erdos287
