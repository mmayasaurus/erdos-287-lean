module
public import W972
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w973P : Nat := 5144681
def w973H : Nat := w973P^511
def w973N : Nat := 6*w973H
def w973Q : Nat := w973N+1
def w973U : Nat := 13590*(w973N/5000)
private theorem w973BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w973BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w973BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w973BasePrime3137 : Nat.Prime 3137 := by norm_num
private theorem w973BasePrime5144681 : Nat.Prime 5144681 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(5,1),(41,1),(3137,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w973BasePrime2 | exact w973BasePrime5 | exact w973BasePrime41 | exact w973BasePrime3137
  · decide +kernel
theorem w973PrimeP : w973P.Prime := w973BasePrime5144681
theorem w973PrimeQ : w973Q.Prime :=
  prime_power_pocklington_fast w973P 511 w973Q 2 w973PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w973Window : intervalExcluded (w973N+1) w973U :=
  prime_power_adjacent_window w973P 510 w973Q w973N w973U 16 2
    w973PrimeP w973PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w973Complete : intervalExcluded 2 w973U :=
  intervalExcluded_join _ _ _ _ w972Complete w973Window (by decide +kernel)
theorem gap_at_least_three_w973 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w973U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w973Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w973PrimeQ
#print axioms w973Window
#print axioms gap_at_least_three_w973
end Erdos287
