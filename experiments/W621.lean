module
public import W620
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w621P : Nat := 784290737
def w621H : Nat := w621P^378
def w621N : Nat := 4*w621H
def w621Q : Nat := w621N+1
def w621U : Nat := 13590*(w621N/5000)
private theorem w621BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w621BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w621BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w621BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w621BasePrime83 : Nat.Prime 83 := by norm_num
private theorem w621BasePrime193 : Nat.Prime 193 := by norm_num
private theorem w621BasePrime1633939 : Nat.Prime 1633939 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(17,1),(83,1),(193,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w621BasePrime2 | exact w621BasePrime3 | exact w621BasePrime17 | exact w621BasePrime83 | exact w621BasePrime193
  · decide +kernel
private theorem w621BasePrime49018171 : Nat.Prime 49018171 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(5,1),(1633939,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w621BasePrime2 | exact w621BasePrime3 | exact w621BasePrime5 | exact w621BasePrime1633939
  · decide +kernel
private theorem w621BasePrime784290737 : Nat.Prime 784290737 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(49018171,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w621BasePrime2 | exact w621BasePrime49018171
  · decide +kernel
theorem w621PrimeP : w621P.Prime := w621BasePrime784290737
theorem w621PrimeQ : w621Q.Prime :=
  prime_power_pocklington_fast w621P 378 w621Q 2 w621PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w621Window : intervalExcluded (w621N+1) w621U :=
  prime_power_adjacent_window w621P 377 w621Q w621N w621U 10 2
    w621PrimeP w621PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w621Complete : intervalExcluded 2 w621U :=
  intervalExcluded_join _ _ _ _ w620Complete w621Window (by decide +kernel)
theorem gap_at_least_three_w621 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w621U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w621Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w621PrimeQ
#print axioms w621Window
#print axioms gap_at_least_three_w621
end Erdos287
