module
public import W883
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w884P : Nat := 400419320837
def w884H : Nat := w884P^294
def w884N : Nat := 4*w884H
def w884Q : Nat := w884N+1
def w884U : Nat := 13590*(w884N/5000)
private theorem w884BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w884BasePrime7879 : Nat.Prime 7879 := by norm_num
private theorem w884BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w884BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w884BasePrime423509 : Nat.Prime 423509 := by norm_num
private theorem w884BasePrime12705271 : Nat.Prime 12705271 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(5,1),(423509,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w884BasePrime2 | exact w884BasePrime3 | exact w884BasePrime5 | exact w884BasePrime423509
  · decide +kernel
private theorem w884BasePrime400419320837 : Nat.Prime 400419320837 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(7879,1),(12705271,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w884BasePrime2 | exact w884BasePrime7879 | exact w884BasePrime12705271
  · decide +kernel
theorem w884PrimeP : w884P.Prime := w884BasePrime400419320837
theorem w884PrimeQ : w884Q.Prime :=
  prime_power_pocklington_fast w884P 294 w884Q 2 w884PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w884Window : intervalExcluded (w884N+1) w884U :=
  prime_power_adjacent_window w884P 293 w884Q w884N w884U 10 2
    w884PrimeP w884PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w884Complete : intervalExcluded 2 w884U :=
  intervalExcluded_join _ _ _ _ w883Complete w884Window (by decide +kernel)
theorem gap_at_least_three_w884 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w884U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w884Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w884PrimeQ
#print axioms w884Window
#print axioms gap_at_least_three_w884
end Erdos287
