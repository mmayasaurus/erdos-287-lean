module
public import W1015
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1016P : Nat := 2980753
def w1016H : Nat := w1016P^531
def w1016N : Nat := 6*w1016H
def w1016Q : Nat := w1016N+1
def w1016U : Nat := 13590*(w1016N/5000)
private theorem w1016BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1016BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1016BasePrime62099 : Nat.Prime 62099 := by norm_num
private theorem w1016BasePrime2980753 : Nat.Prime 2980753 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,4),(3,1),(62099,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1016BasePrime2 | exact w1016BasePrime3 | exact w1016BasePrime62099
  · decide +kernel
theorem w1016PrimeP : w1016P.Prime := w1016BasePrime2980753
theorem w1016PrimeQ : w1016Q.Prime :=
  prime_power_pocklington_fast w1016P 531 w1016Q 2 w1016PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1016Window : intervalExcluded (w1016N+1) w1016U :=
  prime_power_adjacent_window w1016P 530 w1016Q w1016N w1016U 16 2
    w1016PrimeP w1016PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1016Complete : intervalExcluded 2 w1016U :=
  intervalExcluded_join _ _ _ _ w1015Complete w1016Window (by decide +kernel)
theorem gap_at_least_three_w1016 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1016U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1016Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1016PrimeQ
#print axioms w1016Window
#print axioms gap_at_least_three_w1016
end Erdos287
