module
public import W1050
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1051P : Nat := 10695733
def w1051H : Nat := w1051P^490
def w1051N : Nat := 4*w1051H
def w1051Q : Nat := w1051N+1
def w1051U : Nat := 13590*(w1051N/5000)
private theorem w1051BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1051BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1051BasePrime891311 : Nat.Prime 891311 := by norm_num
private theorem w1051BasePrime10695733 : Nat.Prime 10695733 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(891311,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1051BasePrime2 | exact w1051BasePrime3 | exact w1051BasePrime891311
  · decide +kernel
theorem w1051PrimeP : w1051P.Prime := w1051BasePrime10695733
theorem w1051PrimeQ : w1051Q.Prime :=
  prime_power_pocklington_fast w1051P 490 w1051Q 2 w1051PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1051Window : intervalExcluded (w1051N+1) w1051U :=
  prime_power_adjacent_window w1051P 489 w1051Q w1051N w1051U 10 2
    w1051PrimeP w1051PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1051Complete : intervalExcluded 2 w1051U :=
  intervalExcluded_join _ _ _ _ w1050Complete w1051Window (by decide +kernel)
theorem gap_at_least_three_w1051 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1051U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1051Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1051PrimeQ
#print axioms w1051Window
#print axioms gap_at_least_three_w1051
end Erdos287
