module
public import W1350
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1351P : Nat := 9607883
def w1351H : Nat := w1351P^501
def w1351N : Nat := 2*w1351H
def w1351Q : Nat := w1351N+1
def w1351U : Nat := 13590*(w1351N/5000)
private theorem w1351BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1351BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1351BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1351BasePrime10993 : Nat.Prime 10993 := by norm_num
private theorem w1351BasePrime9607883 : Nat.Prime 9607883 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(19,1),(23,1),(10993,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1351BasePrime2 | exact w1351BasePrime19 | exact w1351BasePrime23 | exact w1351BasePrime10993
  · decide +kernel
theorem w1351PrimeP : w1351P.Prime := w1351BasePrime9607883
theorem w1351PrimeQ : w1351Q.Prime :=
  prime_power_pocklington_fast w1351P 501 w1351Q 2 w1351PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1351Window : intervalExcluded (w1351N+1) w1351U :=
  prime_power_adjacent_window w1351P 500 w1351Q w1351N w1351U 5 2
    w1351PrimeP w1351PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1351Complete : intervalExcluded 2 w1351U :=
  intervalExcluded_join _ _ _ _ w1350Complete w1351Window (by decide +kernel)
theorem gap_at_least_three_w1351 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1351U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1351Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1351PrimeQ
#print axioms w1351Window
#print axioms gap_at_least_three_w1351
end Erdos287
