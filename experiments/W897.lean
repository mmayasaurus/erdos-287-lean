module
public import W896
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w897P : Nat := 31905672889
def w897H : Nat := w897P^325
def w897N : Nat := 4*w897H
def w897Q : Nat := w897N+1
def w897U : Nat := 13590*(w897N/5000)
private theorem w897BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w897BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w897BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w897BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w897BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w897BasePrime40993 : Nat.Prime 40993 := by norm_num
private theorem w897BasePrime28285171 : Nat.Prime 28285171 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(5,1),(23,1),(40993,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w897BasePrime2 | exact w897BasePrime3 | exact w897BasePrime5 | exact w897BasePrime23 | exact w897BasePrime40993
  · decide +kernel
private theorem w897BasePrime31905672889 : Nat.Prime 31905672889 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,3),(3,1),(47,1),(28285171,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w897BasePrime2 | exact w897BasePrime3 | exact w897BasePrime47 | exact w897BasePrime28285171
  · decide +kernel
theorem w897PrimeP : w897P.Prime := w897BasePrime31905672889
theorem w897PrimeQ : w897Q.Prime :=
  prime_power_pocklington_fast w897P 325 w897Q 2 w897PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w897Window : intervalExcluded (w897N+1) w897U :=
  prime_power_adjacent_window w897P 324 w897Q w897N w897U 10 2
    w897PrimeP w897PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w897Complete : intervalExcluded 2 w897U :=
  intervalExcluded_join _ _ _ _ w896Complete w897Window (by decide +kernel)
theorem gap_at_least_three_w897 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w897U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w897Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w897PrimeQ
#print axioms w897Window
#print axioms gap_at_least_three_w897
end Erdos287
