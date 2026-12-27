module
public import W889
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w890P : Nat := 4616819
def w890H : Nat := w890P^512
def w890N : Nat := 6*w890H
def w890Q : Nat := w890N+1
def w890U : Nat := 13590*(w890N/5000)
private theorem w890BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w890BasePrime1031 : Nat.Prime 1031 := by norm_num
private theorem w890BasePrime2239 : Nat.Prime 2239 := by norm_num
private theorem w890BasePrime4616819 : Nat.Prime 4616819 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(1031,1),(2239,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w890BasePrime2 | exact w890BasePrime1031 | exact w890BasePrime2239
  · decide +kernel
theorem w890PrimeP : w890P.Prime := w890BasePrime4616819
theorem w890PrimeQ : w890Q.Prime :=
  prime_power_pocklington_fast w890P 512 w890Q 2 w890PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w890Window : intervalExcluded (w890N+1) w890U :=
  prime_power_adjacent_window w890P 511 w890Q w890N w890U 16 2
    w890PrimeP w890PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w890Complete : intervalExcluded 2 w890U :=
  intervalExcluded_join _ _ _ _ w889Complete w890Window (by decide +kernel)
theorem gap_at_least_three_w890 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w890U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w890Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w890PrimeQ
#print axioms w890Window
#print axioms gap_at_least_three_w890
end Erdos287
