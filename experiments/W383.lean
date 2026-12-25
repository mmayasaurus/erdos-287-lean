module
public import W382
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w383P : Nat := 1449163
def w383H : Nat := w383P^539
def w383N : Nat := 4*w383H
def w383Q : Nat := w383N+1
def w383U : Nat := 13590*(w383N/5000)
private theorem w383BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w383BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w383BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w383BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w383BasePrime563 : Nat.Prime 563 := by norm_num
private theorem w383BasePrime1449163 : Nat.Prime 1449163 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(11,1),(13,1),(563,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w383BasePrime2 | exact w383BasePrime3 | exact w383BasePrime11 | exact w383BasePrime13 | exact w383BasePrime563
  · decide +kernel
theorem w383PrimeP : w383P.Prime := w383BasePrime1449163
theorem w383PrimeQ : w383Q.Prime :=
  prime_power_pocklington_fast w383P 539 w383Q 2 w383PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w383Window : intervalExcluded (w383N+1) w383U :=
  prime_power_adjacent_window w383P 538 w383Q w383N w383U 10 2
    w383PrimeP w383PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w383Complete : intervalExcluded 2 w383U :=
  intervalExcluded_join _ _ _ _ w382Complete w383Window (by decide +kernel)
theorem gap_at_least_three_w383 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w383U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w383Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w383PrimeQ
#print axioms w383Window
#print axioms gap_at_least_three_w383
end Erdos287
