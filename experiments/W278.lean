module
public import W277
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w278P : Nat := 5983577
def w278H : Nat := w278P^487
def w278N : Nat := 2*w278H
def w278Q : Nat := w278N+1
def w278U : Nat := 13590*(w278N/5000)
private theorem w278BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w278BasePrime113 : Nat.Prime 113 := by norm_num
private theorem w278BasePrime6619 : Nat.Prime 6619 := by norm_num
private theorem w278BasePrime5983577 : Nat.Prime 5983577 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(113,1),(6619,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w278BasePrime2 | exact w278BasePrime113 | exact w278BasePrime6619
  · decide +kernel
theorem w278PrimeP : w278P.Prime := w278BasePrime5983577
theorem w278PrimeQ : w278Q.Prime :=
  prime_power_pocklington_fast w278P 487 w278Q 2 w278PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w278Window : intervalExcluded (w278N+1) w278U :=
  prime_power_adjacent_window w278P 486 w278Q w278N w278U 5 2
    w278PrimeP w278PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w278Complete : intervalExcluded 2 w278U :=
  intervalExcluded_join _ _ _ _ w277Complete w278Window (by decide +kernel)
theorem gap_at_least_three_w278 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w278U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w278Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w278PrimeQ
#print axioms w278Window
#print axioms gap_at_least_three_w278
end Erdos287
