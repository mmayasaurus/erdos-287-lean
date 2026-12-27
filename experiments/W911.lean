module
public import W910
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w911P : Nat := 3304341749
def w911H : Nat := w911P^359
def w911N : Nat := 2*w911H
def w911Q : Nat := w911N+1
def w911U : Nat := 13590*(w911N/5000)
private theorem w911BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w911BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w911BasePrime223 : Nat.Prime 223 := by norm_num
private theorem w911BasePrime217907 : Nat.Prime 217907 := by norm_num
private theorem w911BasePrime3304341749 : Nat.Prime 3304341749 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(17,1),(223,1),(217907,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w911BasePrime2 | exact w911BasePrime17 | exact w911BasePrime223 | exact w911BasePrime217907
  · decide +kernel
theorem w911PrimeP : w911P.Prime := w911BasePrime3304341749
theorem w911PrimeQ : w911Q.Prime :=
  prime_power_pocklington_fast w911P 359 w911Q 2 w911PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w911Window : intervalExcluded (w911N+1) w911U :=
  prime_power_adjacent_window w911P 358 w911Q w911N w911U 5 2
    w911PrimeP w911PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w911Complete : intervalExcluded 2 w911U :=
  intervalExcluded_join _ _ _ _ w910Complete w911Window (by decide +kernel)
theorem gap_at_least_three_w911 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w911U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w911Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w911PrimeQ
#print axioms w911Window
#print axioms gap_at_least_three_w911
end Erdos287
