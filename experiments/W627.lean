module
public import W626
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w627P : Nat := 14467528301
def w627H : Nat := w627P^331
def w627N : Nat := 6*w627H
def w627Q : Nat := w627N+1
def w627U : Nat := 13590*(w627N/5000)
private theorem w627BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w627BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w627BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w627BasePrime2081 : Nat.Prime 2081 := by norm_num
private theorem w627BasePrime11587 : Nat.Prime 11587 := by norm_num
private theorem w627BasePrime144675283 : Nat.Prime 144675283 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(2081,1),(11587,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w627BasePrime2 | exact w627BasePrime3 | exact w627BasePrime2081 | exact w627BasePrime11587
  · decide +kernel
private theorem w627BasePrime14467528301 : Nat.Prime 14467528301 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,2),(5,2),(144675283,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w627BasePrime2 | exact w627BasePrime5 | exact w627BasePrime144675283
  · decide +kernel
theorem w627PrimeP : w627P.Prime := w627BasePrime14467528301
theorem w627PrimeQ : w627Q.Prime :=
  prime_power_pocklington_fast w627P 331 w627Q 2 w627PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w627Window : intervalExcluded (w627N+1) w627U :=
  prime_power_adjacent_window w627P 330 w627Q w627N w627U 16 2
    w627PrimeP w627PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w627Complete : intervalExcluded 2 w627U :=
  intervalExcluded_join _ _ _ _ w626Complete w627Window (by decide +kernel)
theorem gap_at_least_three_w627 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w627U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w627Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w627PrimeQ
#print axioms w627Window
#print axioms gap_at_least_three_w627
end Erdos287
