module
public import W219
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w220P : Nat := 1012756817
def w220H : Nat := w220P^365
def w220N : Nat := 6*w220H
def w220Q : Nat := w220N+1
def w220U : Nat := 13590*(w220N/5000)
private theorem w220BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w220BasePrime163 : Nat.Prime 163 := by norm_num
private theorem w220BasePrime257 : Nat.Prime 257 := by norm_num
private theorem w220BasePrime1511 : Nat.Prime 1511 := by norm_num
private theorem w220BasePrime1012756817 : Nat.Prime 1012756817 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(163,1),(257,1),(1511,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w220BasePrime2 | exact w220BasePrime163 | exact w220BasePrime257 | exact w220BasePrime1511
  · decide +kernel
theorem w220PrimeP : w220P.Prime := w220BasePrime1012756817
theorem w220PrimeQ : w220Q.Prime :=
  prime_power_pocklington_fast w220P 365 w220Q 2 w220PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w220Window : intervalExcluded (w220N+1) w220U :=
  prime_power_adjacent_window w220P 364 w220Q w220N w220U 16 2
    w220PrimeP w220PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w220Complete : intervalExcluded 2 w220U :=
  intervalExcluded_join _ _ _ _ w219Complete w220Window (by decide +kernel)
theorem gap_at_least_three_w220 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w220U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w220Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w220PrimeQ
#print axioms w220Window
#print axioms gap_at_least_three_w220
end Erdos287
