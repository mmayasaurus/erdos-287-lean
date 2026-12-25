module
public import W656
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w657P : Nat := 132519041
def w657H : Nat := w657P^415
def w657N : Nat := 2*w657H
def w657Q : Nat := w657N+1
def w657U : Nat := 13590*(w657N/5000)
private theorem w657BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w657BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w657BasePrime207061 : Nat.Prime 207061 := by norm_num
private theorem w657BasePrime132519041 : Nat.Prime 132519041 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,7),(5,1),(207061,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w657BasePrime2 | exact w657BasePrime5 | exact w657BasePrime207061
  · decide +kernel
theorem w657PrimeP : w657P.Prime := w657BasePrime132519041
theorem w657PrimeQ : w657Q.Prime :=
  prime_power_pocklington_fast w657P 415 w657Q 2 w657PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w657Window : intervalExcluded (w657N+1) w657U :=
  prime_power_adjacent_window w657P 414 w657Q w657N w657U 5 2
    w657PrimeP w657PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w657Complete : intervalExcluded 2 w657U :=
  intervalExcluded_join _ _ _ _ w656Complete w657Window (by decide +kernel)
theorem gap_at_least_three_w657 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w657U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w657Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w657PrimeQ
#print axioms w657Window
#print axioms gap_at_least_three_w657
end Erdos287
