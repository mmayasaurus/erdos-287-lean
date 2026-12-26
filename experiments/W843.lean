module
public import W842
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w843P : Nat := 25946383
def w843H : Nat := w843P^459
def w843N : Nat := 4*w843H
def w843Q : Nat := w843N+1
def w843U : Nat := 13590*(w843N/5000)
private theorem w843BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w843BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w843BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w843BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w843BasePrime71 : Nat.Prime 71 := by norm_num
private theorem w843BasePrime113 : Nat.Prime 113 := by norm_num
private theorem w843BasePrime25946383 : Nat.Prime 25946383 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(7,2),(11,1),(71,1),(113,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w843BasePrime2 | exact w843BasePrime3 | exact w843BasePrime7 | exact w843BasePrime11 | exact w843BasePrime71 | exact w843BasePrime113
  · decide +kernel
theorem w843PrimeP : w843P.Prime := w843BasePrime25946383
theorem w843PrimeQ : w843Q.Prime :=
  prime_power_pocklington_fast w843P 459 w843Q 2 w843PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w843Window : intervalExcluded (w843N+1) w843U :=
  prime_power_adjacent_window w843P 458 w843Q w843N w843U 10 2
    w843PrimeP w843PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w843Complete : intervalExcluded 2 w843U :=
  intervalExcluded_join _ _ _ _ w842Complete w843Window (by decide +kernel)
theorem gap_at_least_three_w843 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w843U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w843Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w843PrimeQ
#print axioms w843Window
#print axioms gap_at_least_three_w843
end Erdos287
