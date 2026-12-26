module
public import W700
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w701P : Nat := 12068773
def w701H : Nat := w701P^477
def w701N : Nat := 6*w701H
def w701Q : Nat := w701N+1
def w701U : Nat := 13590*(w701N/5000)
private theorem w701BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w701BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w701BasePrime409 : Nat.Prime 409 := by norm_num
private theorem w701BasePrime2459 : Nat.Prime 2459 := by norm_num
private theorem w701BasePrime12068773 : Nat.Prime 12068773 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(409,1),(2459,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w701BasePrime2 | exact w701BasePrime3 | exact w701BasePrime409 | exact w701BasePrime2459
  · decide +kernel
theorem w701PrimeP : w701P.Prime := w701BasePrime12068773
theorem w701PrimeQ : w701Q.Prime :=
  prime_power_pocklington_fast w701P 477 w701Q 2 w701PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w701Window : intervalExcluded (w701N+1) w701U :=
  prime_power_adjacent_window w701P 476 w701Q w701N w701U 16 2
    w701PrimeP w701PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w701Complete : intervalExcluded 2 w701U :=
  intervalExcluded_join _ _ _ _ w700Complete w701Window (by decide +kernel)
theorem gap_at_least_three_w701 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w701U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w701Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w701PrimeQ
#print axioms w701Window
#print axioms gap_at_least_three_w701
end Erdos287
