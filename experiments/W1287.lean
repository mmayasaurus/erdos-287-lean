module
public import W1286
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1287P : Nat := 3159288154453
def w1287H : Nat := w1287P^279
def w1287N : Nat := 4*w1287H
def w1287Q : Nat := w1287N+1
def w1287U : Nat := 13590*(w1287N/5000)
private theorem w1287BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1287BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1287BasePrime73 : Nat.Prime 73 := by norm_num
private theorem w1287BasePrime89783 : Nat.Prime 89783 := by norm_num
private theorem w1287BasePrime40169 : Nat.Prime 40169 := by norm_num
private theorem w1287BasePrime3159288154453 : Nat.Prime 3159288154453 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,2),(3,1),(73,1),(89783,1),(40169,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1287BasePrime2 | exact w1287BasePrime3 | exact w1287BasePrime73 | exact w1287BasePrime89783 | exact w1287BasePrime40169
  · decide +kernel
theorem w1287PrimeP : w1287P.Prime := w1287BasePrime3159288154453
theorem w1287PrimeQ : w1287Q.Prime :=
  prime_power_pocklington_fast w1287P 279 w1287Q 2 w1287PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1287Window : intervalExcluded (w1287N+1) w1287U :=
  prime_power_adjacent_window w1287P 278 w1287Q w1287N w1287U 10 2
    w1287PrimeP w1287PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1287Complete : intervalExcluded 2 w1287U :=
  intervalExcluded_join _ _ _ _ w1286Complete w1287Window (by decide +kernel)
theorem gap_at_least_three_w1287 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1287U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1287Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1287PrimeQ
#print axioms w1287Window
#print axioms gap_at_least_three_w1287
end Erdos287
