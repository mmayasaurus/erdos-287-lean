module
public import W541
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w542P : Nat := 2108518751
def w542H : Nat := w542P^359
def w542N : Nat := 8*w542H
def w542Q : Nat := w542N+1
def w542U : Nat := 13590*(w542N/5000)
private theorem w542BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w542BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w542BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w542BasePrime25951 : Nat.Prime 25951 := by norm_num
private theorem w542BasePrime2108518751 : Nat.Prime 2108518751 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(5,5),(13,1),(25951,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w542BasePrime2 | exact w542BasePrime5 | exact w542BasePrime13 | exact w542BasePrime25951
  · decide +kernel
theorem w542PrimeP : w542P.Prime := w542BasePrime2108518751
theorem w542PrimeQ : w542Q.Prime :=
  prime_power_pocklington_fast w542P 359 w542Q 2 w542PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w542Window : intervalExcluded (w542N+1) w542U :=
  prime_power_adjacent_window w542P 358 w542Q w542N w542U 21 2
    w542PrimeP w542PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w542Complete : intervalExcluded 2 w542U :=
  intervalExcluded_join _ _ _ _ w541Complete w542Window (by decide +kernel)
theorem gap_at_least_three_w542 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w542U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w542Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w542PrimeQ
#print axioms w542Window
#print axioms gap_at_least_three_w542
end Erdos287
