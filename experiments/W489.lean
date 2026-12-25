module
public import W488
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w489P : Nat := 14586877
def w489H : Nat := w489P^466
def w489N : Nat := 4*w489H
def w489Q : Nat := w489N+1
def w489U : Nat := 13590*(w489N/5000)
private theorem w489BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w489BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w489BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w489BasePrime79 : Nat.Prime 79 := by norm_num
private theorem w489BasePrime223 : Nat.Prime 223 := by norm_num
private theorem w489BasePrime14586877 : Nat.Prime 14586877 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,2),(3,2),(23,1),(79,1),(223,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w489BasePrime2 | exact w489BasePrime3 | exact w489BasePrime23 | exact w489BasePrime79 | exact w489BasePrime223
  · decide +kernel
theorem w489PrimeP : w489P.Prime := w489BasePrime14586877
theorem w489PrimeQ : w489Q.Prime :=
  prime_power_pocklington_fast w489P 466 w489Q 2 w489PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w489Window : intervalExcluded (w489N+1) w489U :=
  prime_power_adjacent_window w489P 465 w489Q w489N w489U 10 2
    w489PrimeP w489PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w489Complete : intervalExcluded 2 w489U :=
  intervalExcluded_join _ _ _ _ w488Complete w489Window (by decide +kernel)
theorem gap_at_least_three_w489 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w489U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w489Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w489PrimeQ
#print axioms w489Window
#print axioms gap_at_least_three_w489
end Erdos287
