module
public import W503
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w504P : Nat := 64542016039
def w504H : Nat := w504P^309
def w504N : Nat := 4*w504H
def w504Q : Nat := w504N+1
def w504U : Nat := 13590*(w504N/5000)
private theorem w504BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w504BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w504BasePrime73 : Nat.Prime 73 := by norm_num
private theorem w504BasePrime179 : Nat.Prime 179 := by norm_num
private theorem w504BasePrime823219 : Nat.Prime 823219 := by norm_num
private theorem w504BasePrime64542016039 : Nat.Prime 64542016039 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(73,1),(179,1),(823219,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w504BasePrime2 | exact w504BasePrime3 | exact w504BasePrime73 | exact w504BasePrime179 | exact w504BasePrime823219
  · decide +kernel
theorem w504PrimeP : w504P.Prime := w504BasePrime64542016039
theorem w504PrimeQ : w504Q.Prime :=
  prime_power_pocklington_fast w504P 309 w504Q 2 w504PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w504Window : intervalExcluded (w504N+1) w504U :=
  prime_power_adjacent_window w504P 308 w504Q w504N w504U 10 2
    w504PrimeP w504PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w504Complete : intervalExcluded 2 w504U :=
  intervalExcluded_join _ _ _ _ w503Complete w504Window (by decide +kernel)
theorem gap_at_least_three_w504 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w504U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w504Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w504PrimeQ
#print axioms w504Window
#print axioms gap_at_least_three_w504
end Erdos287
