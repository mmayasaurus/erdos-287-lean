module
public import W331
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w332P : Nat := 6671932039
def w332H : Nat := w332P^337
def w332N : Nat := 4*w332H
def w332Q : Nat := w332N+1
def w332U : Nat := 13590*(w332N/5000)
private theorem w332BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w332BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w332BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w332BasePrime557 : Nat.Prime 557 := by norm_num
private theorem w332BasePrime7649 : Nat.Prime 7649 := by norm_num
private theorem w332BasePrime6671932039 : Nat.Prime 6671932039 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,3),(29,1),(557,1),(7649,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w332BasePrime2 | exact w332BasePrime3 | exact w332BasePrime29 | exact w332BasePrime557 | exact w332BasePrime7649
  · decide +kernel
theorem w332PrimeP : w332P.Prime := w332BasePrime6671932039
theorem w332PrimeQ : w332Q.Prime :=
  prime_power_pocklington_fast w332P 337 w332Q 2 w332PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w332Window : intervalExcluded (w332N+1) w332U :=
  prime_power_adjacent_window w332P 336 w332Q w332N w332U 10 2
    w332PrimeP w332PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w332Complete : intervalExcluded 2 w332U :=
  intervalExcluded_join _ _ _ _ w331Complete w332Window (by decide +kernel)
theorem gap_at_least_three_w332 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w332U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w332Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w332PrimeQ
#print axioms w332Window
#print axioms gap_at_least_three_w332
end Erdos287
