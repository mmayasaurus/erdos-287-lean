module
public import W1051
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1052P : Nat := 12486095801089
def w1052H : Nat := w1052P^263
def w1052N : Nat := 4*w1052H
def w1052Q : Nat := w1052N+1
def w1052U : Nat := 13590*(w1052N/5000)
private theorem w1052BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1052BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1052BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1052BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1052BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1052BasePrime103 : Nat.Prime 103 := by norm_num
private theorem w1052BasePrime113 : Nat.Prime 113 := by norm_num
private theorem w1052BasePrime307 : Nat.Prime 307 := by norm_num
private theorem w1052BasePrime178658651 : Nat.Prime 178658651 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,2),(103,1),(113,1),(307,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1052BasePrime2 | exact w1052BasePrime5 | exact w1052BasePrime103 | exact w1052BasePrime113 | exact w1052BasePrime307
  · decide +kernel
private theorem w1052BasePrime12486095801089 : Nat.Prime 12486095801089 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=31) (factorization:=[(2,8),(3,1),(7,1),(13,1),(178658651,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1052BasePrime2 | exact w1052BasePrime3 | exact w1052BasePrime7 | exact w1052BasePrime13 | exact w1052BasePrime178658651
  · decide +kernel
theorem w1052PrimeP : w1052P.Prime := w1052BasePrime12486095801089
theorem w1052PrimeQ : w1052Q.Prime :=
  prime_power_pocklington_fast w1052P 263 w1052Q 2 w1052PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1052Window : intervalExcluded (w1052N+1) w1052U :=
  prime_power_adjacent_window w1052P 262 w1052Q w1052N w1052U 10 2
    w1052PrimeP w1052PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1052Complete : intervalExcluded 2 w1052U :=
  intervalExcluded_join _ _ _ _ w1051Complete w1052Window (by decide +kernel)
theorem gap_at_least_three_w1052 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1052U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1052Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1052PrimeQ
#print axioms w1052Window
#print axioms gap_at_least_three_w1052
end Erdos287
