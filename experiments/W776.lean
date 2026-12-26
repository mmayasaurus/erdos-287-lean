module
public import W775
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w776P : Nat := 4443403
def w776H : Nat := w776P^510
def w776N : Nat := 4*w776H
def w776Q : Nat := w776N+1
def w776U : Nat := 13590*(w776N/5000)
private theorem w776BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w776BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w776BasePrime787 : Nat.Prime 787 := by norm_num
private theorem w776BasePrime941 : Nat.Prime 941 := by norm_num
private theorem w776BasePrime4443403 : Nat.Prime 4443403 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(787,1),(941,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w776BasePrime2 | exact w776BasePrime3 | exact w776BasePrime787 | exact w776BasePrime941
  · decide +kernel
theorem w776PrimeP : w776P.Prime := w776BasePrime4443403
theorem w776PrimeQ : w776Q.Prime :=
  prime_power_pocklington_fast w776P 510 w776Q 2 w776PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w776Window : intervalExcluded (w776N+1) w776U :=
  prime_power_adjacent_window w776P 509 w776Q w776N w776U 10 2
    w776PrimeP w776PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w776Complete : intervalExcluded 2 w776U :=
  intervalExcluded_join _ _ _ _ w775Complete w776Window (by decide +kernel)
theorem gap_at_least_three_w776 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w776U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w776Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w776PrimeQ
#print axioms w776Window
#print axioms gap_at_least_three_w776
end Erdos287
