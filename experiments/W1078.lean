module
public import W1077
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1078P : Nat := 788235135299
def w1078H : Nat := w1078P^290
def w1078N : Nat := 6*w1078H
def w1078Q : Nat := w1078N+1
def w1078U : Nat := 13590*(w1078N/5000)
private theorem w1078BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1078BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1078BasePrime27077 : Nat.Prime 27077 := by norm_num
private theorem w1078BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1078BasePrime107 : Nat.Prime 107 := by norm_num
private theorem w1078BasePrime109 : Nat.Prime 109 := by norm_num
private theorem w1078BasePrime1119649 : Nat.Prime 1119649 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,5),(3,1),(107,1),(109,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1078BasePrime2 | exact w1078BasePrime3 | exact w1078BasePrime107 | exact w1078BasePrime109
  · decide +kernel
private theorem w1078BasePrime788235135299 : Nat.Prime 788235135299 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(13,1),(27077,1),(1119649,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1078BasePrime2 | exact w1078BasePrime13 | exact w1078BasePrime27077 | exact w1078BasePrime1119649
  · decide +kernel
theorem w1078PrimeP : w1078P.Prime := w1078BasePrime788235135299
theorem w1078PrimeQ : w1078Q.Prime :=
  prime_power_pocklington_fast w1078P 290 w1078Q 2 w1078PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1078Window : intervalExcluded (w1078N+1) w1078U :=
  prime_power_adjacent_window w1078P 289 w1078Q w1078N w1078U 16 2
    w1078PrimeP w1078PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1078Complete : intervalExcluded 2 w1078U :=
  intervalExcluded_join _ _ _ _ w1077Complete w1078Window (by decide +kernel)
theorem gap_at_least_three_w1078 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1078U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1078Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1078PrimeQ
#print axioms w1078Window
#print axioms gap_at_least_three_w1078
end Erdos287
