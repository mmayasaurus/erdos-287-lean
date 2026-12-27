module
public import W943
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w944P : Nat := 10031743
def w944H : Nat := w944P^489
def w944N : Nat := 6*w944H
def w944Q : Nat := w944N-1
def w944U : Nat := 13590*(w944Q/5000)
private theorem w944BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w944BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w944BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w944BasePrime26539 : Nat.Prime 26539 := by norm_num
private theorem w944BasePrime10031743 : Nat.Prime 10031743 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,3),(7,1),(26539,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w944BasePrime2 | exact w944BasePrime3 | exact w944BasePrime7 | exact w944BasePrime26539
  · decide +kernel
theorem w944PrimeP : w944P.Prime := w944BasePrime10031743
theorem w944PrimeQ : w944Q.Prime :=
  companion_pair_pocklington w944P 489 w944Q w944N 3 11377 w944PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w944Window : intervalExcluded (w944Q+1) w944U :=
  prime_power_adjacent_window_both w944Q 0 w944P 488 w944Q w944U 2 16
    w944PrimeQ w944PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w944Complete : intervalExcluded 2 w944U :=
  intervalExcluded_join _ _ _ _ w943Complete w944Window (by decide +kernel)
theorem gap_at_least_three_w944 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w944U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w944Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w944PrimeQ
#print axioms w944Window
#print axioms gap_at_least_three_w944
end Erdos287
