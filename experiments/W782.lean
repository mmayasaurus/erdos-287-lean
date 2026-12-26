module
public import W781
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w782P : Nat := 580684781
def w782H : Nat := w782P^387
def w782N : Nat := 2*w782H
def w782Q : Nat := w782N+1
def w782U : Nat := 13590*(w782N/5000)
private theorem w782BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w782BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w782BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w782BasePrime859 : Nat.Prime 859 := by norm_num
private theorem w782BasePrime1116701 : Nat.Prime 1116701 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,2),(13,1),(859,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w782BasePrime2 | exact w782BasePrime5 | exact w782BasePrime13 | exact w782BasePrime859
  · decide +kernel
private theorem w782BasePrime2233403 : Nat.Prime 2233403 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(1116701,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w782BasePrime2 | exact w782BasePrime1116701
  · decide +kernel
private theorem w782BasePrime580684781 : Nat.Prime 580684781 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,2),(5,1),(13,1),(2233403,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w782BasePrime2 | exact w782BasePrime5 | exact w782BasePrime13 | exact w782BasePrime2233403
  · decide +kernel
theorem w782PrimeP : w782P.Prime := w782BasePrime580684781
theorem w782PrimeQ : w782Q.Prime :=
  prime_power_pocklington_fast w782P 387 w782Q 2 w782PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w782Window : intervalExcluded (w782N+1) w782U :=
  prime_power_adjacent_window w782P 386 w782Q w782N w782U 5 2
    w782PrimeP w782PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w782Complete : intervalExcluded 2 w782U :=
  intervalExcluded_join _ _ _ _ w781Complete w782Window (by decide +kernel)
theorem gap_at_least_three_w782 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w782U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w782Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w782PrimeQ
#print axioms w782Window
#print axioms gap_at_least_three_w782
end Erdos287
