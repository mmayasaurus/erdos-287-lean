module
public import W1145
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1146P : Nat := 6378011
def w1146H : Nat := w1146P^509
def w1146N : Nat := 2*w1146H
def w1146Q : Nat := w1146N+1
def w1146U : Nat := 13590*(w1146N/5000)
private theorem w1146BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1146BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1146BasePrime73 : Nat.Prime 73 := by norm_num
private theorem w1146BasePrime8737 : Nat.Prime 8737 := by norm_num
private theorem w1146BasePrime6378011 : Nat.Prime 6378011 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(5,1),(73,1),(8737,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1146BasePrime2 | exact w1146BasePrime5 | exact w1146BasePrime73 | exact w1146BasePrime8737
  · decide +kernel
theorem w1146PrimeP : w1146P.Prime := w1146BasePrime6378011
theorem w1146PrimeQ : w1146Q.Prime :=
  prime_power_pocklington_fast w1146P 509 w1146Q 2 w1146PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1146Window : intervalExcluded (w1146N+1) w1146U :=
  prime_power_adjacent_window w1146P 508 w1146Q w1146N w1146U 5 2
    w1146PrimeP w1146PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1146Complete : intervalExcluded 2 w1146U :=
  intervalExcluded_join _ _ _ _ w1145Complete w1146Window (by decide +kernel)
theorem gap_at_least_three_w1146 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1146U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1146Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1146PrimeQ
#print axioms w1146Window
#print axioms gap_at_least_three_w1146
end Erdos287
