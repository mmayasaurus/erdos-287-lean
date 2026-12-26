module
public import W774
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w775P : Nat := 67420831
def w775H : Nat := w775P^433
def w775N : Nat := 6*w775H
def w775Q : Nat := w775N+1
def w775U : Nat := 13590*(w775N/5000)
private theorem w775BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w775BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w775BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w775BasePrime211 : Nat.Prime 211 := by norm_num
private theorem w775BasePrime10651 : Nat.Prime 10651 := by norm_num
private theorem w775BasePrime67420831 : Nat.Prime 67420831 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(5,1),(211,1),(10651,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w775BasePrime2 | exact w775BasePrime3 | exact w775BasePrime5 | exact w775BasePrime211 | exact w775BasePrime10651
  · decide +kernel
theorem w775PrimeP : w775P.Prime := w775BasePrime67420831
theorem w775PrimeQ : w775Q.Prime :=
  prime_power_pocklington_fast w775P 433 w775Q 2 w775PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w775Window : intervalExcluded (w775N+1) w775U :=
  prime_power_adjacent_window w775P 432 w775Q w775N w775U 16 2
    w775PrimeP w775PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w775Complete : intervalExcluded 2 w775U :=
  intervalExcluded_join _ _ _ _ w774Complete w775Window (by decide +kernel)
theorem gap_at_least_three_w775 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w775U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w775Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w775PrimeQ
#print axioms w775Window
#print axioms gap_at_least_three_w775
end Erdos287
