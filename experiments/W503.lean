module
public import W502
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w503P : Nat := 82330068713
def w503H : Nat := w503P^306
def w503N : Nat := 4*w503H
def w503Q : Nat := w503N+1
def w503U : Nat := 13590*(w503N/5000)
private theorem w503BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w503BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w503BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w503BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w503BasePrime891481 : Nat.Prime 891481 := by norm_num
private theorem w503BasePrime5348887 : Nat.Prime 5348887 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(3,1),(891481,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w503BasePrime2 | exact w503BasePrime3 | exact w503BasePrime891481
  · decide +kernel
private theorem w503BasePrime10291258589 : Nat.Prime 10291258589 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(13,1),(37,1),(5348887,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w503BasePrime2 | exact w503BasePrime13 | exact w503BasePrime37 | exact w503BasePrime5348887
  · decide +kernel
private theorem w503BasePrime82330068713 : Nat.Prime 82330068713 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(10291258589,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w503BasePrime2 | exact w503BasePrime10291258589
  · decide +kernel
theorem w503PrimeP : w503P.Prime := w503BasePrime82330068713
theorem w503PrimeQ : w503Q.Prime :=
  prime_power_pocklington_fast w503P 306 w503Q 2 w503PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w503Window : intervalExcluded (w503N+1) w503U :=
  prime_power_adjacent_window w503P 305 w503Q w503N w503U 10 2
    w503PrimeP w503PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w503Complete : intervalExcluded 2 w503U :=
  intervalExcluded_join _ _ _ _ w502Complete w503Window (by decide +kernel)
theorem gap_at_least_three_w503 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w503U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w503Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w503PrimeQ
#print axioms w503Window
#print axioms gap_at_least_three_w503
end Erdos287
