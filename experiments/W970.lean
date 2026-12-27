module
public import W969
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w970P : Nat := 3809131
def w970H : Nat := w970P^521
def w970N : Nat := 6*w970H
def w970Q : Nat := w970N+1
def w970U : Nat := 13590*(w970N/5000)
private theorem w970BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w970BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w970BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w970BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w970BasePrime9767 : Nat.Prime 9767 := by norm_num
private theorem w970BasePrime3809131 : Nat.Prime 3809131 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(5,1),(13,1),(9767,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w970BasePrime2 | exact w970BasePrime3 | exact w970BasePrime5 | exact w970BasePrime13 | exact w970BasePrime9767
  · decide +kernel
theorem w970PrimeP : w970P.Prime := w970BasePrime3809131
theorem w970PrimeQ : w970Q.Prime :=
  prime_power_pocklington_fast w970P 521 w970Q 2 w970PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w970Window : intervalExcluded (w970N+1) w970U :=
  prime_power_adjacent_window w970P 520 w970Q w970N w970U 16 2
    w970PrimeP w970PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w970Complete : intervalExcluded 2 w970U :=
  intervalExcluded_join _ _ _ _ w969Complete w970Window (by decide +kernel)
theorem gap_at_least_three_w970 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w970U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w970Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w970PrimeQ
#print axioms w970Window
#print axioms gap_at_least_three_w970
end Erdos287
