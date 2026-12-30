module
public import W1344
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1345P : Nat := 611024653
def w1345H : Nat := w1345P^398
def w1345N : Nat := 4*w1345H
def w1345Q : Nat := w1345N+1
def w1345U : Nat := 13590*(w1345N/5000)
private theorem w1345BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1345BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1345BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1345BasePrime241 : Nat.Prime 241 := by norm_num
private theorem w1345BasePrime10061 : Nat.Prime 10061 := by norm_num
private theorem w1345BasePrime611024653 : Nat.Prime 611024653 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,2),(3,2),(7,1),(241,1),(10061,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1345BasePrime2 | exact w1345BasePrime3 | exact w1345BasePrime7 | exact w1345BasePrime241 | exact w1345BasePrime10061
  · decide +kernel
theorem w1345PrimeP : w1345P.Prime := w1345BasePrime611024653
theorem w1345PrimeQ : w1345Q.Prime :=
  prime_power_pocklington_fast w1345P 398 w1345Q 2 w1345PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1345Window : intervalExcluded (w1345N+1) w1345U :=
  prime_power_adjacent_window w1345P 397 w1345Q w1345N w1345U 10 2
    w1345PrimeP w1345PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1345Complete : intervalExcluded 2 w1345U :=
  intervalExcluded_join _ _ _ _ w1344Complete w1345Window (by decide +kernel)
theorem gap_at_least_three_w1345 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1345U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1345Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1345PrimeQ
#print axioms w1345Window
#print axioms gap_at_least_three_w1345
end Erdos287
