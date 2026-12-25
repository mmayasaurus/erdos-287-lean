module
public import W508
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w509P : Nat := 93934801
def w509H : Nat := w509P^419
def w509N : Nat := 6*w509H
def w509Q : Nat := w509N+1
def w509U : Nat := 13590*(w509N/5000)
private theorem w509BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w509BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w509BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w509BasePrime97 : Nat.Prime 97 := by norm_num
private theorem w509BasePrime269 : Nat.Prime 269 := by norm_num
private theorem w509BasePrime93934801 : Nat.Prime 93934801 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=29) (factorization:=[(2,4),(3,2),(5,2),(97,1),(269,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w509BasePrime2 | exact w509BasePrime3 | exact w509BasePrime5 | exact w509BasePrime97 | exact w509BasePrime269
  · decide +kernel
theorem w509PrimeP : w509P.Prime := w509BasePrime93934801
theorem w509PrimeQ : w509Q.Prime :=
  prime_power_pocklington_fast w509P 419 w509Q 2 w509PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w509Window : intervalExcluded (w509N+1) w509U :=
  prime_power_adjacent_window w509P 418 w509Q w509N w509U 16 2
    w509PrimeP w509PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w509Complete : intervalExcluded 2 w509U :=
  intervalExcluded_join _ _ _ _ w508Complete w509Window (by decide +kernel)
theorem gap_at_least_three_w509 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w509U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w509Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w509PrimeQ
#print axioms w509Window
#print axioms gap_at_least_three_w509
end Erdos287
