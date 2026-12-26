module
public import W691
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w692P : Nat := 8504362409
def w692H : Nat := w692P^340
def w692N : Nat := 6*w692H
def w692Q : Nat := w692N+1
def w692U : Nat := 13590*(w692N/5000)
private theorem w692BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w692BasePrime101 : Nat.Prime 101 := by norm_num
private theorem w692BasePrime1213 : Nat.Prime 1213 := by norm_num
private theorem w692BasePrime8677 : Nat.Prime 8677 := by norm_num
private theorem w692BasePrime8504362409 : Nat.Prime 8504362409 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(101,1),(1213,1),(8677,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w692BasePrime2 | exact w692BasePrime101 | exact w692BasePrime1213 | exact w692BasePrime8677
  · decide +kernel
theorem w692PrimeP : w692P.Prime := w692BasePrime8504362409
theorem w692PrimeQ : w692Q.Prime :=
  prime_power_pocklington_fast w692P 340 w692Q 2 w692PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w692Window : intervalExcluded (w692N+1) w692U :=
  prime_power_adjacent_window w692P 339 w692Q w692N w692U 16 2
    w692PrimeP w692PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w692Complete : intervalExcluded 2 w692U :=
  intervalExcluded_join _ _ _ _ w691Complete w692Window (by decide +kernel)
theorem gap_at_least_three_w692 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w692U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w692Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w692PrimeQ
#print axioms w692Window
#print axioms gap_at_least_three_w692
end Erdos287
