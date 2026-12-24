module
public import W215
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w216P : Nat := 7891709443
def w216H : Nat := w216P^332
def w216N : Nat := 6*w216H
def w216Q : Nat := w216N+1
def w216U : Nat := 13590*(w216N/5000)
private theorem w216BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w216BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w216BasePrime163613 : Nat.Prime 163613 := by norm_num
private theorem w216BasePrime8039 : Nat.Prime 8039 := by norm_num
private theorem w216BasePrime7891709443 : Nat.Prime 7891709443 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(163613,1),(8039,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w216BasePrime2 | exact w216BasePrime3 | exact w216BasePrime163613 | exact w216BasePrime8039
  · decide +kernel
theorem w216PrimeP : w216P.Prime := w216BasePrime7891709443
theorem w216PrimeQ : w216Q.Prime :=
  prime_power_pocklington_fast w216P 332 w216Q 2 w216PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w216Window : intervalExcluded (w216N+1) w216U :=
  prime_power_adjacent_window w216P 331 w216Q w216N w216U 16 2
    w216PrimeP w216PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w216Complete : intervalExcluded 2 w216U :=
  intervalExcluded_join _ _ _ _ w215Complete w216Window (by decide +kernel)
theorem gap_at_least_three_w216 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w216U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w216Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w216PrimeQ
#print axioms w216Window
#print axioms gap_at_least_three_w216
end Erdos287
