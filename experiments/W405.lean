module
public import W404
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w405P : Nat := 1924968307
def w405H : Nat := w405P^358
def w405N : Nat := 4*w405H
def w405Q : Nat := w405N+1
def w405U : Nat := 13590*(w405N/5000)
private theorem w405BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w405BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w405BasePrime107 : Nat.Prime 107 := by norm_num
private theorem w405BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w405BasePrime7349 : Nat.Prime 7349 := by norm_num
private theorem w405BasePrime2998393 : Nat.Prime 2998393 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,3),(3,1),(17,1),(7349,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w405BasePrime2 | exact w405BasePrime3 | exact w405BasePrime17 | exact w405BasePrime7349
  · decide +kernel
private theorem w405BasePrime1924968307 : Nat.Prime 1924968307 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(3,1),(107,1),(2998393,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w405BasePrime2 | exact w405BasePrime3 | exact w405BasePrime107 | exact w405BasePrime2998393
  · decide +kernel
theorem w405PrimeP : w405P.Prime := w405BasePrime1924968307
theorem w405PrimeQ : w405Q.Prime :=
  prime_power_pocklington_fast w405P 358 w405Q 2 w405PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w405Window : intervalExcluded (w405N+1) w405U :=
  prime_power_adjacent_window w405P 357 w405Q w405N w405U 10 2
    w405PrimeP w405PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w405Complete : intervalExcluded 2 w405U :=
  intervalExcluded_join _ _ _ _ w404Complete w405Window (by decide +kernel)
theorem gap_at_least_three_w405 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w405U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w405Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w405PrimeQ
#print axioms w405Window
#print axioms gap_at_least_three_w405
end Erdos287
