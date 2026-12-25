module
public import W449
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w450P : Nat := 111825547
def w450H : Nat := w450P^414
def w450N : Nat := 4*w450H
def w450Q : Nat := w450N+1
def w450U : Nat := 13590*(w450N/5000)
private theorem w450BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w450BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w450BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w450BasePrime67 : Nat.Prime 67 := by norm_num
private theorem w450BasePrime811 : Nat.Prime 811 := by norm_num
private theorem w450BasePrime111825547 : Nat.Prime 111825547 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(7,3),(67,1),(811,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w450BasePrime2 | exact w450BasePrime3 | exact w450BasePrime7 | exact w450BasePrime67 | exact w450BasePrime811
  · decide +kernel
theorem w450PrimeP : w450P.Prime := w450BasePrime111825547
theorem w450PrimeQ : w450Q.Prime :=
  prime_power_pocklington_fast w450P 414 w450Q 2 w450PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w450Window : intervalExcluded (w450N+1) w450U :=
  prime_power_adjacent_window w450P 413 w450Q w450N w450U 10 2
    w450PrimeP w450PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w450Complete : intervalExcluded 2 w450U :=
  intervalExcluded_join _ _ _ _ w449Complete w450Window (by decide +kernel)
theorem gap_at_least_three_w450 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w450U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w450Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w450PrimeQ
#print axioms w450Window
#print axioms gap_at_least_three_w450
end Erdos287
