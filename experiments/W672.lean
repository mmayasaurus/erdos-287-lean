module
public import W671
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w672P : Nat := 1842616879
def w672H : Nat := w672P^364
def w672N : Nat := 2*w672H
def w672Q : Nat := w672N-1
def w672U : Nat := 13590*(w672Q/5000)
private theorem w672BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w672BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w672BasePrime109 : Nat.Prime 109 := by norm_num
private theorem w672BasePrime167 : Nat.Prime 167 := by norm_num
private theorem w672BasePrime16871 : Nat.Prime 16871 := by norm_num
private theorem w672BasePrime1842616879 : Nat.Prime 1842616879 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(109,1),(167,1),(16871,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w672BasePrime2 | exact w672BasePrime3 | exact w672BasePrime109 | exact w672BasePrime167 | exact w672BasePrime16871
  · decide +kernel
theorem w672PrimeP : w672P.Prime := w672BasePrime1842616879
theorem w672PrimeQ : w672Q.Prime :=
  companion_pair_pocklington w672P 364 w672Q w672N 5 11206 w672PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w672Window : intervalExcluded (w672Q+1) w672U :=
  prime_power_adjacent_window_both w672Q 0 w672P 363 w672Q w672U 2 5
    w672PrimeQ w672PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w672Complete : intervalExcluded 2 w672U :=
  intervalExcluded_join _ _ _ _ w671Complete w672Window (by decide +kernel)
theorem gap_at_least_three_w672 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w672U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w672Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w672PrimeQ
#print axioms w672Window
#print axioms gap_at_least_three_w672
end Erdos287
