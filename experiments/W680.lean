module
public import W679
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w680P : Nat := 3189706699
def w680H : Nat := w680P^355
def w680N : Nat := 4*w680H
def w680Q : Nat := w680N+1
def w680U : Nat := 13590*(w680N/5000)
private theorem w680BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w680BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w680BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w680BasePrime167 : Nat.Prime 167 := by norm_num
private theorem w680BasePrime159167 : Nat.Prime 159167 := by norm_num
private theorem w680BasePrime265808891 : Nat.Prime 265808891 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(167,1),(159167,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w680BasePrime2 | exact w680BasePrime5 | exact w680BasePrime167 | exact w680BasePrime159167
  · decide +kernel
private theorem w680BasePrime531617783 : Nat.Prime 531617783 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(265808891,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w680BasePrime2 | exact w680BasePrime265808891
  · decide +kernel
private theorem w680BasePrime3189706699 : Nat.Prime 3189706699 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(531617783,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w680BasePrime2 | exact w680BasePrime3 | exact w680BasePrime531617783
  · decide +kernel
theorem w680PrimeP : w680P.Prime := w680BasePrime3189706699
theorem w680PrimeQ : w680Q.Prime :=
  prime_power_pocklington_fast w680P 355 w680Q 2 w680PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w680Window : intervalExcluded (w680N+1) w680U :=
  prime_power_adjacent_window w680P 354 w680Q w680N w680U 10 2
    w680PrimeP w680PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w680Complete : intervalExcluded 2 w680U :=
  intervalExcluded_join _ _ _ _ w679Complete w680Window (by decide +kernel)
theorem gap_at_least_three_w680 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w680U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w680Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w680PrimeQ
#print axioms w680Window
#print axioms gap_at_least_three_w680
end Erdos287
