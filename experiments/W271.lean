module
public import W270
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w271P : Nat := 32040928163
def w271H : Nat := w271P^314
def w271N : Nat := 4*w271H
def w271Q : Nat := w271N+1
def w271U : Nat := 13590*(w271N/5000)
private theorem w271BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w271BasePrime71821 : Nat.Prime 71821 := by norm_num
private theorem w271BasePrime223061 : Nat.Prime 223061 := by norm_num
private theorem w271BasePrime32040928163 : Nat.Prime 32040928163 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(71821,1),(223061,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w271BasePrime2 | exact w271BasePrime71821 | exact w271BasePrime223061
  · decide +kernel
theorem w271PrimeP : w271P.Prime := w271BasePrime32040928163
theorem w271PrimeQ : w271Q.Prime :=
  prime_power_pocklington_fast w271P 314 w271Q 2 w271PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w271Window : intervalExcluded (w271N+1) w271U :=
  prime_power_adjacent_window w271P 313 w271Q w271N w271U 10 2
    w271PrimeP w271PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w271Complete : intervalExcluded 2 w271U :=
  intervalExcluded_join _ _ _ _ w270Complete w271Window (by decide +kernel)
theorem gap_at_least_three_w271 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w271U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w271Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w271PrimeQ
#print axioms w271Window
#print axioms gap_at_least_three_w271
end Erdos287
