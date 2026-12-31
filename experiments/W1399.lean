module
public import W1398
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1399P : Nat := 8328127
def w1399H : Nat := w1399P^507
def w1399N : Nat := 4*w1399H
def w1399Q : Nat := w1399N+1
def w1399U : Nat := 13590*(w1399N/5000)
private theorem w1399BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1399BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1399BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1399BasePrime69401 : Nat.Prime 69401 := by norm_num
private theorem w1399BasePrime1388021 : Nat.Prime 1388021 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(69401,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1399BasePrime2 | exact w1399BasePrime5 | exact w1399BasePrime69401
  · decide +kernel
private theorem w1399BasePrime8328127 : Nat.Prime 8328127 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,1),(1388021,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1399BasePrime2 | exact w1399BasePrime3 | exact w1399BasePrime1388021
  · decide +kernel
theorem w1399PrimeP : w1399P.Prime := w1399BasePrime8328127
theorem w1399PrimeQ : w1399Q.Prime :=
  prime_power_pocklington_fast w1399P 507 w1399Q 2 w1399PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1399Window : intervalExcluded (w1399N+1) w1399U :=
  prime_power_adjacent_window w1399P 506 w1399Q w1399N w1399U 10 2
    w1399PrimeP w1399PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1399Complete : intervalExcluded 2 w1399U :=
  intervalExcluded_join _ _ _ _ w1398Complete w1399Window (by decide +kernel)
theorem gap_at_least_three_w1399 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1399U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1399Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1399PrimeQ
#print axioms w1399Window
#print axioms gap_at_least_three_w1399
end Erdos287
