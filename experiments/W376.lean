module
public import W375
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w376P : Nat := 6975433
def w376H : Nat := w376P^485
def w376N : Nat := 6*w376H
def w376Q : Nat := w376N+1
def w376U : Nat := 13590*(w376N/5000)
private theorem w376BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w376BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w376BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w376BasePrime5099 : Nat.Prime 5099 := by norm_num
private theorem w376BasePrime6975433 : Nat.Prime 6975433 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=31) (factorization:=[(2,3),(3,2),(19,1),(5099,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w376BasePrime2 | exact w376BasePrime3 | exact w376BasePrime19 | exact w376BasePrime5099
  · decide +kernel
theorem w376PrimeP : w376P.Prime := w376BasePrime6975433
theorem w376PrimeQ : w376Q.Prime :=
  prime_power_pocklington_fast w376P 485 w376Q 2 w376PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w376Window : intervalExcluded (w376N+1) w376U :=
  prime_power_adjacent_window w376P 484 w376Q w376N w376U 16 2
    w376PrimeP w376PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w376Complete : intervalExcluded 2 w376U :=
  intervalExcluded_join _ _ _ _ w375Complete w376Window (by decide +kernel)
theorem gap_at_least_three_w376 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w376U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w376Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w376PrimeQ
#print axioms w376Window
#print axioms gap_at_least_three_w376
end Erdos287
