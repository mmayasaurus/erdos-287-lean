module
public import W822
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w823P : Nat := 9486047078671
def w823H : Nat := w823P^262
def w823N : Nat := 6*w823H
def w823Q : Nat := w823N+1
def w823U : Nat := 13590*(w823N/5000)
private theorem w823BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w823BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w823BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w823BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w823BasePrime59 : Nat.Prime 59 := by norm_num
private theorem w823BasePrime113 : Nat.Prime 113 := by norm_num
private theorem w823BasePrime179651 : Nat.Prime 179651 := by norm_num
private theorem w823BasePrime316201569289 : Nat.Prime 316201569289 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=29) (factorization:=[(2,3),(3,1),(11,1),(59,1),(113,1),(179651,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w823BasePrime2 | exact w823BasePrime3 | exact w823BasePrime11 | exact w823BasePrime59 | exact w823BasePrime113 | exact w823BasePrime179651
  · decide +kernel
private theorem w823BasePrime9486047078671 : Nat.Prime 9486047078671 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(5,1),(316201569289,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w823BasePrime2 | exact w823BasePrime3 | exact w823BasePrime5 | exact w823BasePrime316201569289
  · decide +kernel
theorem w823PrimeP : w823P.Prime := w823BasePrime9486047078671
theorem w823PrimeQ : w823Q.Prime :=
  prime_power_pocklington_fast w823P 262 w823Q 2 w823PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w823Window : intervalExcluded (w823N+1) w823U :=
  prime_power_adjacent_window w823P 261 w823Q w823N w823U 16 2
    w823PrimeP w823PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w823Complete : intervalExcluded 2 w823U :=
  intervalExcluded_join _ _ _ _ w822Complete w823Window (by decide +kernel)
theorem gap_at_least_three_w823 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w823U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w823Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w823PrimeQ
#print axioms w823Window
#print axioms gap_at_least_three_w823
end Erdos287
