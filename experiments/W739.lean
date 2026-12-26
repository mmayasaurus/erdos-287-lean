module
public import W738
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w739P : Nat := 2238491
def w739H : Nat := w739P^533
def w739N : Nat := 2*w739H
def w739Q : Nat := w739N+1
def w739U : Nat := 13590*(w739N/5000)
private theorem w739BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w739BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w739BasePrime223849 : Nat.Prime 223849 := by norm_num
private theorem w739BasePrime2238491 : Nat.Prime 2238491 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(223849,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w739BasePrime2 | exact w739BasePrime5 | exact w739BasePrime223849
  · decide +kernel
theorem w739PrimeP : w739P.Prime := w739BasePrime2238491
theorem w739PrimeQ : w739Q.Prime :=
  prime_power_pocklington_fast w739P 533 w739Q 2 w739PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w739Window : intervalExcluded (w739N+1) w739U :=
  prime_power_adjacent_window w739P 532 w739Q w739N w739U 5 2
    w739PrimeP w739PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w739Complete : intervalExcluded 2 w739U :=
  intervalExcluded_join _ _ _ _ w738Complete w739Window (by decide +kernel)
theorem gap_at_least_three_w739 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w739U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w739Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w739PrimeQ
#print axioms w739Window
#print axioms gap_at_least_three_w739
end Erdos287
