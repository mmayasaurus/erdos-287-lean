module
public import W956
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w957P : Nat := 75466637
def w957H : Nat := w957P^435
def w957N : Nat := 2*w957H
def w957Q : Nat := w957N+1
def w957U : Nat := 13590*(w957N/5000)
private theorem w957BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w957BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w957BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w957BasePrime224603 : Nat.Prime 224603 := by norm_num
private theorem w957BasePrime2695237 : Nat.Prime 2695237 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(224603,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w957BasePrime2 | exact w957BasePrime3 | exact w957BasePrime224603
  · decide +kernel
private theorem w957BasePrime75466637 : Nat.Prime 75466637 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(7,1),(2695237,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w957BasePrime2 | exact w957BasePrime7 | exact w957BasePrime2695237
  · decide +kernel
theorem w957PrimeP : w957P.Prime := w957BasePrime75466637
theorem w957PrimeQ : w957Q.Prime :=
  prime_power_pocklington_fast w957P 435 w957Q 2 w957PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w957Window : intervalExcluded (w957N+1) w957U :=
  prime_power_adjacent_window w957P 434 w957Q w957N w957U 5 2
    w957PrimeP w957PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w957Complete : intervalExcluded 2 w957U :=
  intervalExcluded_join _ _ _ _ w956Complete w957Window (by decide +kernel)
theorem gap_at_least_three_w957 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w957U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w957Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w957PrimeQ
#print axioms w957Window
#print axioms gap_at_least_three_w957
end Erdos287
