module
public import W573
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w574P : Nat := 2740333
def w574H : Nat := w574P^521
def w574N : Nat := 4*w574H
def w574Q : Nat := w574N+1
def w574U : Nat := 13590*(w574N/5000)
private theorem w574BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w574BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w574BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w574BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w574BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w574BasePrime101 : Nat.Prime 101 := by norm_num
private theorem w574BasePrime2740333 : Nat.Prime 2740333 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,2),(3,1),(7,1),(17,1),(19,1),(101,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w574BasePrime2 | exact w574BasePrime3 | exact w574BasePrime7 | exact w574BasePrime17 | exact w574BasePrime19 | exact w574BasePrime101
  · decide +kernel
theorem w574PrimeP : w574P.Prime := w574BasePrime2740333
theorem w574PrimeQ : w574Q.Prime :=
  prime_power_pocklington_fast w574P 521 w574Q 2 w574PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w574Window : intervalExcluded (w574N+1) w574U :=
  prime_power_adjacent_window w574P 520 w574Q w574N w574U 10 2
    w574PrimeP w574PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w574Complete : intervalExcluded 2 w574U :=
  intervalExcluded_join _ _ _ _ w573Complete w574Window (by decide +kernel)
theorem gap_at_least_three_w574 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w574U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w574Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w574PrimeQ
#print axioms w574Window
#print axioms gap_at_least_three_w574
end Erdos287
