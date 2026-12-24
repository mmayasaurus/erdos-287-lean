module
public import W286
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w287P : Nat := 10222607
def w287H : Nat := w287P^471
def w287N : Nat := 6*w287H
def w287Q : Nat := w287N+1
def w287U : Nat := 13590*(w287N/5000)
private theorem w287BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w287BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w287BasePrime331 : Nat.Prime 331 := by norm_num
private theorem w287BasePrime1103 : Nat.Prime 1103 := by norm_num
private theorem w287BasePrime5111303 : Nat.Prime 5111303 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(7,1),(331,1),(1103,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w287BasePrime2 | exact w287BasePrime7 | exact w287BasePrime331 | exact w287BasePrime1103
  · decide +kernel
private theorem w287BasePrime10222607 : Nat.Prime 10222607 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(5111303,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w287BasePrime2 | exact w287BasePrime5111303
  · decide +kernel
theorem w287PrimeP : w287P.Prime := w287BasePrime10222607
theorem w287PrimeQ : w287Q.Prime :=
  prime_power_pocklington_fast w287P 471 w287Q 2 w287PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w287Window : intervalExcluded (w287N+1) w287U :=
  prime_power_adjacent_window w287P 470 w287Q w287N w287U 16 2
    w287PrimeP w287PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w287Complete : intervalExcluded 2 w287U :=
  intervalExcluded_join _ _ _ _ w286Complete w287Window (by decide +kernel)
theorem gap_at_least_three_w287 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w287U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w287Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w287PrimeQ
#print axioms w287Window
#print axioms gap_at_least_three_w287
end Erdos287
