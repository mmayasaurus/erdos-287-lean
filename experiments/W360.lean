module
public import W359
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w360P : Nat := 1578607
def w360H : Nat := w360P^535
def w360N : Nat := 4*w360H
def w360Q : Nat := w360N+1
def w360U : Nat := 13590*(w360N/5000)
private theorem w360BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w360BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w360BasePrime263101 : Nat.Prime 263101 := by norm_num
private theorem w360BasePrime1578607 : Nat.Prime 1578607 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(3,1),(263101,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w360BasePrime2 | exact w360BasePrime3 | exact w360BasePrime263101
  · decide +kernel
theorem w360PrimeP : w360P.Prime := w360BasePrime1578607
theorem w360PrimeQ : w360Q.Prime :=
  prime_power_pocklington_fast w360P 535 w360Q 2 w360PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w360Window : intervalExcluded (w360N+1) w360U :=
  prime_power_adjacent_window w360P 534 w360Q w360N w360U 10 2
    w360PrimeP w360PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w360Complete : intervalExcluded 2 w360U :=
  intervalExcluded_join _ _ _ _ w359Complete w360Window (by decide +kernel)
theorem gap_at_least_three_w360 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w360U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w360Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w360PrimeQ
#print axioms w360Window
#print axioms gap_at_least_three_w360
end Erdos287
