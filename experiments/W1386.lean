module
public import W1385
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1386P : Nat := 159213010919
def w1386H : Nat := w1386P^313
def w1386N : Nat := 2*w1386H
def w1386Q : Nat := w1386N+1
def w1386U : Nat := 13590*(w1386N/5000)
private theorem w1386BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1386BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1386BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w1386BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1386BasePrime293 : Nat.Prime 293 := by norm_num
private theorem w1386BasePrime2593 : Nat.Prime 2593 := by norm_num
private theorem w1386BasePrime15194981 : Nat.Prime 15194981 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(293,1),(2593,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1386BasePrime2 | exact w1386BasePrime5 | exact w1386BasePrime293 | exact w1386BasePrime2593
  · decide +kernel
private theorem w1386BasePrime159213010919 : Nat.Prime 159213010919 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(13,2),(31,1),(15194981,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1386BasePrime2 | exact w1386BasePrime13 | exact w1386BasePrime31 | exact w1386BasePrime15194981
  · decide +kernel
theorem w1386PrimeP : w1386P.Prime := w1386BasePrime159213010919
theorem w1386PrimeQ : w1386Q.Prime :=
  prime_power_pocklington_fast w1386P 313 w1386Q 2 w1386PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1386Window : intervalExcluded (w1386N+1) w1386U :=
  prime_power_adjacent_window w1386P 312 w1386Q w1386N w1386U 5 2
    w1386PrimeP w1386PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1386Complete : intervalExcluded 2 w1386U :=
  intervalExcluded_join _ _ _ _ w1385Complete w1386Window (by decide +kernel)
theorem gap_at_least_three_w1386 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1386U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1386Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1386PrimeQ
#print axioms w1386Window
#print axioms gap_at_least_three_w1386
end Erdos287
