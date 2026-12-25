module
public import W555
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w556P : Nat := 35247077
def w556H : Nat := w556P^444
def w556N : Nat := 2*w556H
def w556Q : Nat := w556N-1
def w556U : Nat := 13590*(w556Q/5000)
private theorem w556BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w556BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w556BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w556BasePrime59 : Nat.Prime 59 := by norm_num
private theorem w556BasePrime127 : Nat.Prime 127 := by norm_num
private theorem w556BasePrime8811769 : Nat.Prime 8811769 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,3),(3,1),(7,2),(59,1),(127,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w556BasePrime2 | exact w556BasePrime3 | exact w556BasePrime7 | exact w556BasePrime59 | exact w556BasePrime127
  · decide +kernel
private theorem w556BasePrime35247077 : Nat.Prime 35247077 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(8811769,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w556BasePrime2 | exact w556BasePrime8811769
  · decide +kernel
theorem w556PrimeP : w556P.Prime := w556BasePrime35247077
theorem w556PrimeQ : w556Q.Prime :=
  companion_pair_pocklington w556P 444 w556Q w556N 9 11134 w556PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w556Window : intervalExcluded (w556Q+1) w556U :=
  prime_power_adjacent_window_both w556Q 0 w556P 443 w556Q w556U 2 5
    w556PrimeQ w556PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w556Complete : intervalExcluded 2 w556U :=
  intervalExcluded_join _ _ _ _ w555Complete w556Window (by decide +kernel)
theorem gap_at_least_three_w556 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w556U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w556Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w556PrimeQ
#print axioms w556Window
#print axioms gap_at_least_three_w556
end Erdos287
