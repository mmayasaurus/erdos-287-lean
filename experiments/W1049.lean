module
public import W1048
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1049P : Nat := 994922054683
def w1049H : Nat := w1049P^287
def w1049N : Nat := 6*w1049H
def w1049Q : Nat := w1049N+1
def w1049U : Nat := 13590*(w1049N/5000)
private theorem w1049BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1049BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1049BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1049BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1049BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w1049BasePrime71 : Nat.Prime 71 := by norm_num
private theorem w1049BasePrime107 : Nat.Prime 107 := by norm_num
private theorem w1049BasePrime157 : Nat.Prime 157 := by norm_num
private theorem w1049BasePrime336349579 : Nat.Prime 336349579 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,1),(3,1),(47,1),(71,1),(107,1),(157,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1049BasePrime2 | exact w1049BasePrime3 | exact w1049BasePrime47 | exact w1049BasePrime71 | exact w1049BasePrime107 | exact w1049BasePrime157
  · decide +kernel
private theorem w1049BasePrime994922054683 : Nat.Prime 994922054683 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(17,1),(29,1),(336349579,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1049BasePrime2 | exact w1049BasePrime3 | exact w1049BasePrime17 | exact w1049BasePrime29 | exact w1049BasePrime336349579
  · decide +kernel
theorem w1049PrimeP : w1049P.Prime := w1049BasePrime994922054683
theorem w1049PrimeQ : w1049Q.Prime :=
  prime_power_pocklington_fast w1049P 287 w1049Q 2 w1049PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1049Window : intervalExcluded (w1049N+1) w1049U :=
  prime_power_adjacent_window w1049P 286 w1049Q w1049N w1049U 16 2
    w1049PrimeP w1049PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1049Complete : intervalExcluded 2 w1049U :=
  intervalExcluded_join _ _ _ _ w1048Complete w1049Window (by decide +kernel)
theorem gap_at_least_three_w1049 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1049U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1049Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1049PrimeQ
#print axioms w1049Window
#print axioms gap_at_least_three_w1049
end Erdos287
