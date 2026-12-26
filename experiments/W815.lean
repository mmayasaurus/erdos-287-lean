module
public import W814
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w815P : Nat := 831626209
def w815H : Nat := w815P^381
def w815N : Nat := 4*w815H
def w815Q : Nat := w815N+1
def w815U : Nat := 13590*(w815N/5000)
private theorem w815BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w815BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w815BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w815BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w815BasePrime11149 : Nat.Prime 11149 := by norm_num
private theorem w815BasePrime831626209 : Nat.Prime 831626209 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,5),(3,2),(7,1),(37,1),(11149,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w815BasePrime2 | exact w815BasePrime3 | exact w815BasePrime7 | exact w815BasePrime37 | exact w815BasePrime11149
  · decide +kernel
theorem w815PrimeP : w815P.Prime := w815BasePrime831626209
theorem w815PrimeQ : w815Q.Prime :=
  prime_power_pocklington_fast w815P 381 w815Q 2 w815PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w815Window : intervalExcluded (w815N+1) w815U :=
  prime_power_adjacent_window w815P 380 w815Q w815N w815U 10 2
    w815PrimeP w815PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w815Complete : intervalExcluded 2 w815U :=
  intervalExcluded_join _ _ _ _ w814Complete w815Window (by decide +kernel)
theorem gap_at_least_three_w815 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w815U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w815Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w815PrimeQ
#print axioms w815Window
#print axioms gap_at_least_three_w815
end Erdos287
