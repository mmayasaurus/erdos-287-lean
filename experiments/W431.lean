module
public import W430
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w431P : Nat := 1876359437
def w431H : Nat := w431P^359
def w431N : Nat := 2*w431H
def w431Q : Nat := w431N+1
def w431U : Nat := 13590*(w431N/5000)
private theorem w431BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w431BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w431BasePrime569 : Nat.Prime 569 := by norm_num
private theorem w431BasePrime117773 : Nat.Prime 117773 := by norm_num
private theorem w431BasePrime1876359437 : Nat.Prime 1876359437 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,2),(7,1),(569,1),(117773,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w431BasePrime2 | exact w431BasePrime7 | exact w431BasePrime569 | exact w431BasePrime117773
  · decide +kernel
theorem w431PrimeP : w431P.Prime := w431BasePrime1876359437
theorem w431PrimeQ : w431Q.Prime :=
  prime_power_pocklington_fast w431P 359 w431Q 2 w431PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w431Window : intervalExcluded (w431N+1) w431U :=
  prime_power_adjacent_window w431P 358 w431Q w431N w431U 5 2
    w431PrimeP w431PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w431Complete : intervalExcluded 2 w431U :=
  intervalExcluded_join _ _ _ _ w430Complete w431Window (by decide +kernel)
theorem gap_at_least_three_w431 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w431U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w431Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w431PrimeQ
#print axioms w431Window
#print axioms gap_at_least_three_w431
end Erdos287
