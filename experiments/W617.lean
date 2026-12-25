module
public import W616
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w617P : Nat := 13670953
def w617H : Nat := w617P^471
def w617N : Nat := 4*w617H
def w617Q : Nat := w617N+1
def w617U : Nat := 13590*(w617N/5000)
private theorem w617BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w617BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w617BasePrime569623 : Nat.Prime 569623 := by norm_num
private theorem w617BasePrime13670953 : Nat.Prime 13670953 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,3),(3,1),(569623,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w617BasePrime2 | exact w617BasePrime3 | exact w617BasePrime569623
  · decide +kernel
theorem w617PrimeP : w617P.Prime := w617BasePrime13670953
theorem w617PrimeQ : w617Q.Prime :=
  prime_power_pocklington_fast w617P 471 w617Q 2 w617PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w617Window : intervalExcluded (w617N+1) w617U :=
  prime_power_adjacent_window w617P 470 w617Q w617N w617U 10 2
    w617PrimeP w617PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w617Complete : intervalExcluded 2 w617U :=
  intervalExcluded_join _ _ _ _ w616Complete w617Window (by decide +kernel)
theorem gap_at_least_three_w617 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w617U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w617Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w617PrimeQ
#print axioms w617Window
#print axioms gap_at_least_three_w617
end Erdos287
