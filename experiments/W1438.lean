module
public import W1437
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1438P : Nat := 60944549712659
def w1438H : Nat := w1438P^255
def w1438N : Nat := 2*w1438H
def w1438Q : Nat := w1438N+1
def w1438U : Nat := 13590*(w1438N/5000)
private theorem w1438BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1438BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w1438BasePrime967 : Nat.Prime 967 := by norm_num
private theorem w1438BasePrime18287 : Nat.Prime 18287 := by norm_num
private theorem w1438BasePrime46573 : Nat.Prime 46573 := by norm_num
private theorem w1438BasePrime60944549712659 : Nat.Prime 60944549712659 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(37,1),(967,1),(18287,1),(46573,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1438BasePrime2 | exact w1438BasePrime37 | exact w1438BasePrime967 | exact w1438BasePrime18287 | exact w1438BasePrime46573
  · decide +kernel
theorem w1438PrimeP : w1438P.Prime := w1438BasePrime60944549712659
theorem w1438PrimeQ : w1438Q.Prime :=
  prime_power_pocklington_fast w1438P 255 w1438Q 2 w1438PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1438Window : intervalExcluded (w1438N+1) w1438U :=
  prime_power_adjacent_window w1438P 254 w1438Q w1438N w1438U 5 2
    w1438PrimeP w1438PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1438Complete : intervalExcluded 2 w1438U :=
  intervalExcluded_join _ _ _ _ w1437Complete w1438Window (by decide +kernel)
theorem gap_at_least_three_w1438 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1438U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1438Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1438PrimeQ
#print axioms w1438Window
#print axioms gap_at_least_three_w1438
end Erdos287
