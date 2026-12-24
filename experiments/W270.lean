module
public import W269
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w270P : Nat := 4353661475509
def w270H : Nat := w270P^261
def w270N : Nat := 4*w270H
def w270Q : Nat := w270N+1
def w270U : Nat := 13590*(w270N/5000)
private theorem w270BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w270BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w270BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w270BasePrime59 : Nat.Prime 59 := by norm_num
private theorem w270BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w270BasePrime84449 : Nat.Prime 84449 := by norm_num
private theorem w270BasePrime6249227 : Nat.Prime 6249227 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(37,1),(84449,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w270BasePrime2 | exact w270BasePrime37 | exact w270BasePrime84449
  · decide +kernel
private theorem w270BasePrime1474817573 : Nat.Prime 1474817573 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(59,1),(6249227,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w270BasePrime2 | exact w270BasePrime59 | exact w270BasePrime6249227
  · decide +kernel
private theorem w270BasePrime362805122959 : Nat.Prime 362805122959 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(41,1),(1474817573,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w270BasePrime2 | exact w270BasePrime3 | exact w270BasePrime41 | exact w270BasePrime1474817573
  · decide +kernel
private theorem w270BasePrime4353661475509 : Nat.Prime 4353661475509 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(362805122959,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w270BasePrime2 | exact w270BasePrime3 | exact w270BasePrime362805122959
  · decide +kernel
theorem w270PrimeP : w270P.Prime := w270BasePrime4353661475509
theorem w270PrimeQ : w270Q.Prime :=
  prime_power_pocklington_fast w270P 261 w270Q 2 w270PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w270Window : intervalExcluded (w270N+1) w270U :=
  prime_power_adjacent_window w270P 260 w270Q w270N w270U 10 2
    w270PrimeP w270PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w270Complete : intervalExcluded 2 w270U :=
  intervalExcluded_join _ _ _ _ w269Complete w270Window (by decide +kernel)
theorem gap_at_least_three_w270 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w270U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w270Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w270PrimeQ
#print axioms w270Window
#print axioms gap_at_least_three_w270
end Erdos287
