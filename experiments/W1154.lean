module
public import W1153
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1154P : Nat := 1173918377
def w1154H : Nat := w1154P^382
def w1154N : Nat := 4*w1154H
def w1154Q : Nat := w1154N+1
def w1154U : Nat := 13590*(w1154N/5000)
private theorem w1154BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1154BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1154BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1154BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1154BasePrime30119 : Nat.Prime 30119 := by norm_num
private theorem w1154BasePrime5059993 : Nat.Prime 5059993 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,1),(7,1),(30119,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1154BasePrime2 | exact w1154BasePrime3 | exact w1154BasePrime7 | exact w1154BasePrime30119
  · decide +kernel
private theorem w1154BasePrime1173918377 : Nat.Prime 1173918377 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(29,1),(5059993,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1154BasePrime2 | exact w1154BasePrime29 | exact w1154BasePrime5059993
  · decide +kernel
theorem w1154PrimeP : w1154P.Prime := w1154BasePrime1173918377
theorem w1154PrimeQ : w1154Q.Prime :=
  prime_power_pocklington_fast w1154P 382 w1154Q 2 w1154PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1154Window : intervalExcluded (w1154N+1) w1154U :=
  prime_power_adjacent_window w1154P 381 w1154Q w1154N w1154U 10 2
    w1154PrimeP w1154PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1154Complete : intervalExcluded 2 w1154U :=
  intervalExcluded_join _ _ _ _ w1153Complete w1154Window (by decide +kernel)
theorem gap_at_least_three_w1154 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1154U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1154Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1154PrimeQ
#print axioms w1154Window
#print axioms gap_at_least_three_w1154
end Erdos287
