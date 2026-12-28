module
public import W1169
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1170P : Nat := 17318947
def w1170H : Nat := w1170P^479
def w1170N : Nat := 6*w1170H
def w1170Q : Nat := w1170N+1
def w1170U : Nat := 13590*(w1170N/5000)
private theorem w1170BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1170BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1170BasePrime83 : Nat.Prime 83 := by norm_num
private theorem w1170BasePrime419 : Nat.Prime 419 := by norm_num
private theorem w1170BasePrime17318947 : Nat.Prime 17318947 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(83,2),(419,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1170BasePrime2 | exact w1170BasePrime3 | exact w1170BasePrime83 | exact w1170BasePrime419
  · decide +kernel
theorem w1170PrimeP : w1170P.Prime := w1170BasePrime17318947
theorem w1170PrimeQ : w1170Q.Prime :=
  prime_power_pocklington_fast w1170P 479 w1170Q 2 w1170PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1170Window : intervalExcluded (w1170N+1) w1170U :=
  prime_power_adjacent_window w1170P 478 w1170Q w1170N w1170U 16 2
    w1170PrimeP w1170PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1170Complete : intervalExcluded 2 w1170U :=
  intervalExcluded_join _ _ _ _ w1169Complete w1170Window (by decide +kernel)
theorem gap_at_least_three_w1170 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1170U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1170Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1170PrimeQ
#print axioms w1170Window
#print axioms gap_at_least_three_w1170
end Erdos287
