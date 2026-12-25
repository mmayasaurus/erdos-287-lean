module
public import W668
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w669P : Nat := 321652269047
def w669H : Nat := w669P^293
def w669N : Nat := 8*w669H
def w669Q : Nat := w669N+1
def w669U : Nat := 13590*(w669N/5000)
private theorem w669BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w669BasePrime12893 : Nat.Prime 12893 := by norm_num
private theorem w669BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w669BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w669BasePrime138599 : Nat.Prime 138599 := by norm_num
private theorem w669BasePrime12473911 : Nat.Prime 12473911 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(3,2),(5,1),(138599,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w669BasePrime2 | exact w669BasePrime3 | exact w669BasePrime5 | exact w669BasePrime138599
  · decide +kernel
private theorem w669BasePrime321652269047 : Nat.Prime 321652269047 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(12893,1),(12473911,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w669BasePrime2 | exact w669BasePrime12893 | exact w669BasePrime12473911
  · decide +kernel
theorem w669PrimeP : w669P.Prime := w669BasePrime321652269047
theorem w669PrimeQ : w669Q.Prime :=
  prime_power_pocklington_fast w669P 293 w669Q 2 w669PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w669Window : intervalExcluded (w669N+1) w669U :=
  prime_power_adjacent_window w669P 292 w669Q w669N w669U 21 2
    w669PrimeP w669PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w669Complete : intervalExcluded 2 w669U :=
  intervalExcluded_join _ _ _ _ w668Complete w669Window (by decide +kernel)
theorem gap_at_least_three_w669 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w669U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w669Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w669PrimeQ
#print axioms w669Window
#print axioms gap_at_least_three_w669
end Erdos287
