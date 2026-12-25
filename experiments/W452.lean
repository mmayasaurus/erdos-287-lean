module
public import W451
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w452P : Nat := 5560039
def w452H : Nat := w452P^494
def w452N : Nat := 6*w452H
def w452Q : Nat := w452N+1
def w452U : Nat := 13590*(w452N/5000)
private theorem w452BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w452BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w452BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w452BasePrime28081 : Nat.Prime 28081 := by norm_num
private theorem w452BasePrime5560039 : Nat.Prime 5560039 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(11,1),(28081,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w452BasePrime2 | exact w452BasePrime3 | exact w452BasePrime11 | exact w452BasePrime28081
  · decide +kernel
theorem w452PrimeP : w452P.Prime := w452BasePrime5560039
theorem w452PrimeQ : w452Q.Prime :=
  prime_power_pocklington_fast w452P 494 w452Q 2 w452PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w452Window : intervalExcluded (w452N+1) w452U :=
  prime_power_adjacent_window w452P 493 w452Q w452N w452U 16 2
    w452PrimeP w452PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w452Complete : intervalExcluded 2 w452U :=
  intervalExcluded_join _ _ _ _ w451Complete w452Window (by decide +kernel)
theorem gap_at_least_three_w452 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w452U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w452Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w452PrimeQ
#print axioms w452Window
#print axioms gap_at_least_three_w452
end Erdos287
