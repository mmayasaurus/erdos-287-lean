module
public import W765
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w766P : Nat := 6211937857
def w766H : Nat := w766P^346
def w766N : Nat := 4*w766H
def w766Q : Nat := w766N+1
def w766U : Nat := 13590*(w766N/5000)
private theorem w766BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w766BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w766BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w766BasePrime72869 : Nat.Prime 72869 := by norm_num
private theorem w766BasePrime5392307 : Nat.Prime 5392307 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(37,1),(72869,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w766BasePrime2 | exact w766BasePrime37 | exact w766BasePrime72869
  · decide +kernel
private theorem w766BasePrime32353843 : Nat.Prime 32353843 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,1),(5392307,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w766BasePrime2 | exact w766BasePrime3 | exact w766BasePrime5392307
  · decide +kernel
private theorem w766BasePrime6211937857 : Nat.Prime 6211937857 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,6),(3,1),(32353843,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w766BasePrime2 | exact w766BasePrime3 | exact w766BasePrime32353843
  · decide +kernel
theorem w766PrimeP : w766P.Prime := w766BasePrime6211937857
theorem w766PrimeQ : w766Q.Prime :=
  prime_power_pocklington_fast w766P 346 w766Q 2 w766PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w766Window : intervalExcluded (w766N+1) w766U :=
  prime_power_adjacent_window w766P 345 w766Q w766N w766U 10 2
    w766PrimeP w766PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w766Complete : intervalExcluded 2 w766U :=
  intervalExcluded_join _ _ _ _ w765Complete w766Window (by decide +kernel)
theorem gap_at_least_three_w766 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w766U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w766Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w766PrimeQ
#print axioms w766Window
#print axioms gap_at_least_three_w766
end Erdos287
