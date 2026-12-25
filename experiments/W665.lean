module
public import W664
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w665P : Nat := 8653103
def w665H : Nat := w665P^486
def w665N : Nat := 4*w665H
def w665Q : Nat := w665N+1
def w665U : Nat := 13590*(w665N/5000)
private theorem w665BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w665BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w665BasePrime307 : Nat.Prime 307 := by norm_num
private theorem w665BasePrime829 : Nat.Prime 829 := by norm_num
private theorem w665BasePrime8653103 : Nat.Prime 8653103 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(17,1),(307,1),(829,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w665BasePrime2 | exact w665BasePrime17 | exact w665BasePrime307 | exact w665BasePrime829
  · decide +kernel
theorem w665PrimeP : w665P.Prime := w665BasePrime8653103
theorem w665PrimeQ : w665Q.Prime :=
  prime_power_pocklington_fast w665P 486 w665Q 2 w665PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w665Window : intervalExcluded (w665N+1) w665U :=
  prime_power_adjacent_window w665P 485 w665Q w665N w665U 10 2
    w665PrimeP w665PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w665Complete : intervalExcluded 2 w665U :=
  intervalExcluded_join _ _ _ _ w664Complete w665Window (by decide +kernel)
theorem gap_at_least_three_w665 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w665U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w665Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w665PrimeQ
#print axioms w665Window
#print axioms gap_at_least_three_w665
end Erdos287
