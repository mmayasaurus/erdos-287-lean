module
public import W413
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w414P : Nat := 8488940519
def w414H : Nat := w414P^335
def w414N : Nat := 2*w414H
def w414Q : Nat := w414N+1
def w414U : Nat := 13590*(w414N/5000)
private theorem w414BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w414BasePrime8693 : Nat.Prime 8693 := by norm_num
private theorem w414BasePrime488263 : Nat.Prime 488263 := by norm_num
private theorem w414BasePrime8488940519 : Nat.Prime 8488940519 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(8693,1),(488263,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w414BasePrime2 | exact w414BasePrime8693 | exact w414BasePrime488263
  · decide +kernel
theorem w414PrimeP : w414P.Prime := w414BasePrime8488940519
theorem w414PrimeQ : w414Q.Prime :=
  prime_power_pocklington_fast w414P 335 w414Q 2 w414PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w414Window : intervalExcluded (w414N+1) w414U :=
  prime_power_adjacent_window w414P 334 w414Q w414N w414U 5 2
    w414PrimeP w414PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w414Complete : intervalExcluded 2 w414U :=
  intervalExcluded_join _ _ _ _ w413Complete w414Window (by decide +kernel)
theorem gap_at_least_three_w414 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w414U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w414Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w414PrimeQ
#print axioms w414Window
#print axioms gap_at_least_three_w414
end Erdos287
