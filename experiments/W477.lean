module
public import W476
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w477P : Nat := 18588253
def w477H : Nat := w477P^459
def w477N : Nat := 4*w477H
def w477Q : Nat := w477N+1
def w477U : Nat := 13590*(w477N/5000)
private theorem w477BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w477BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w477BasePrime41 : Nat.Prime 41 := by norm_num
private theorem w477BasePrime37781 : Nat.Prime 37781 := by norm_num
private theorem w477BasePrime18588253 : Nat.Prime 18588253 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(41,1),(37781,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w477BasePrime2 | exact w477BasePrime3 | exact w477BasePrime41 | exact w477BasePrime37781
  · decide +kernel
theorem w477PrimeP : w477P.Prime := w477BasePrime18588253
theorem w477PrimeQ : w477Q.Prime :=
  prime_power_pocklington_fast w477P 459 w477Q 2 w477PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w477Window : intervalExcluded (w477N+1) w477U :=
  prime_power_adjacent_window w477P 458 w477Q w477N w477U 10 2
    w477PrimeP w477PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w477Complete : intervalExcluded 2 w477U :=
  intervalExcluded_join _ _ _ _ w476Complete w477Window (by decide +kernel)
theorem gap_at_least_three_w477 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w477U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w477Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w477PrimeQ
#print axioms w477Window
#print axioms gap_at_least_three_w477
end Erdos287
