module
public import W904
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w905P : Nat := 17310001470253
def w905H : Nat := w905P^258
def w905N : Nat := 10*w905H
def w905Q : Nat := w905N+1
def w905U : Nat := 13590*(w905N/5000)
private theorem w905BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w905BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w905BasePrime59 : Nat.Prime 59 := by norm_num
private theorem w905BasePrime4243 : Nat.Prime 4243 := by norm_num
private theorem w905BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w905BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w905BasePrime103 : Nat.Prime 103 := by norm_num
private theorem w905BasePrime5762233 : Nat.Prime 5762233 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,3),(7,1),(37,1),(103,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w905BasePrime2 | exact w905BasePrime3 | exact w905BasePrime7 | exact w905BasePrime37 | exact w905BasePrime103
  · decide +kernel
private theorem w905BasePrime17310001470253 : Nat.Prime 17310001470253 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,2),(3,1),(59,1),(4243,1),(5762233,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w905BasePrime2 | exact w905BasePrime3 | exact w905BasePrime59 | exact w905BasePrime4243 | exact w905BasePrime5762233
  · decide +kernel
theorem w905PrimeP : w905P.Prime := w905BasePrime17310001470253
theorem w905PrimeQ : w905Q.Prime :=
  prime_power_pocklington_fast w905P 258 w905Q 2 w905PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w905Window : intervalExcluded (w905N+1) w905U :=
  prime_power_adjacent_window w905P 257 w905Q w905N w905U 27 2
    w905PrimeP w905PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w905Complete : intervalExcluded 2 w905U :=
  intervalExcluded_join _ _ _ _ w904Complete w905Window (by decide +kernel)
theorem gap_at_least_three_w905 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w905U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w905Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w905PrimeQ
#print axioms w905Window
#print axioms gap_at_least_three_w905
end Erdos287
