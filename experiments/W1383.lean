module
public import W1382
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1383P : Nat := 29759441
def w1383H : Nat := w1383P^469
def w1383N : Nat := 6*w1383H
def w1383Q : Nat := w1383N+1
def w1383U : Nat := 13590*(w1383N/5000)
private theorem w1383BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1383BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1383BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w1383BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w1383BasePrime211 : Nat.Prime 211 := by norm_num
private theorem w1383BasePrime29759441 : Nat.Prime 29759441 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,4),(5,1),(41,1),(43,1),(211,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1383BasePrime2 | exact w1383BasePrime5 | exact w1383BasePrime41 | exact w1383BasePrime43 | exact w1383BasePrime211
  · decide +kernel
theorem w1383PrimeP : w1383P.Prime := w1383BasePrime29759441
theorem w1383PrimeQ : w1383Q.Prime :=
  prime_power_pocklington_fast w1383P 469 w1383Q 2 w1383PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1383Window : intervalExcluded (w1383N+1) w1383U :=
  prime_power_adjacent_window w1383P 468 w1383Q w1383N w1383U 16 2
    w1383PrimeP w1383PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1383Complete : intervalExcluded 2 w1383U :=
  intervalExcluded_join _ _ _ _ w1382Complete w1383Window (by decide +kernel)
theorem gap_at_least_three_w1383 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1383U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1383Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1383PrimeQ
#print axioms w1383Window
#print axioms gap_at_least_three_w1383
end Erdos287
