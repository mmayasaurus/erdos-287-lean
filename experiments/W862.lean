module
public import W861
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w862P : Nat := 10213057
def w862H : Nat := w862P^486
def w862N : Nat := 4*w862H
def w862Q : Nat := w862N+1
def w862U : Nat := 13590*(w862N/5000)
private theorem w862BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w862BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w862BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w862BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w862BasePrime149 : Nat.Prime 149 := by norm_num
private theorem w862BasePrime10213057 : Nat.Prime 10213057 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,6),(3,2),(7,1),(17,1),(149,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w862BasePrime2 | exact w862BasePrime3 | exact w862BasePrime7 | exact w862BasePrime17 | exact w862BasePrime149
  · decide +kernel
theorem w862PrimeP : w862P.Prime := w862BasePrime10213057
theorem w862PrimeQ : w862Q.Prime :=
  prime_power_pocklington_fast w862P 486 w862Q 2 w862PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w862Window : intervalExcluded (w862N+1) w862U :=
  prime_power_adjacent_window w862P 485 w862Q w862N w862U 10 2
    w862PrimeP w862PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w862Complete : intervalExcluded 2 w862U :=
  intervalExcluded_join _ _ _ _ w861Complete w862Window (by decide +kernel)
theorem gap_at_least_three_w862 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w862U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w862Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w862PrimeQ
#print axioms w862Window
#print axioms gap_at_least_three_w862
end Erdos287
