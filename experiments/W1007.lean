module
public import W1006
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1007P : Nat := 933144986603
def w1007H : Nat := w1007P^287
def w1007N : Nat := 8*w1007H
def w1007Q : Nat := w1007N+1
def w1007U : Nat := 13590*(w1007N/5000)
private theorem w1007BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1007BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1007BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w1007BasePrime751 : Nat.Prime 751 := by norm_num
private theorem w1007BasePrime144481 : Nat.Prime 144481 := by norm_num
private theorem w1007BasePrime466572493301 : Nat.Prime 466572493301 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,2),(43,1),(751,1),(144481,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1007BasePrime2 | exact w1007BasePrime5 | exact w1007BasePrime43 | exact w1007BasePrime751 | exact w1007BasePrime144481
  · decide +kernel
private theorem w1007BasePrime933144986603 : Nat.Prime 933144986603 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(466572493301,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1007BasePrime2 | exact w1007BasePrime466572493301
  · decide +kernel
theorem w1007PrimeP : w1007P.Prime := w1007BasePrime933144986603
theorem w1007PrimeQ : w1007Q.Prime :=
  prime_power_pocklington_fast w1007P 287 w1007Q 2 w1007PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1007Window : intervalExcluded (w1007N+1) w1007U :=
  prime_power_adjacent_window w1007P 286 w1007Q w1007N w1007U 21 2
    w1007PrimeP w1007PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1007Complete : intervalExcluded 2 w1007U :=
  intervalExcluded_join _ _ _ _ w1006Complete w1007Window (by decide +kernel)
theorem gap_at_least_three_w1007 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1007U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1007Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1007PrimeQ
#print axioms w1007Window
#print axioms gap_at_least_three_w1007
end Erdos287
