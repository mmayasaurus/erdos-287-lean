module
public import W582
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w583P : Nat := 490685673581
def w583H : Nat := w583P^287
def w583N : Nat := 8*w583H
def w583Q : Nat := w583N+1
def w583U : Nat := 13590*(w583N/5000)
private theorem w583BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w583BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w583BasePrime10499 : Nat.Prime 10499 := by norm_num
private theorem w583BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w583BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w583BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w583BasePrime79 : Nat.Prime 79 := by norm_num
private theorem w583BasePrime2336821 : Nat.Prime 2336821 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,1),(5,1),(17,1),(29,1),(79,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w583BasePrime2 | exact w583BasePrime3 | exact w583BasePrime5 | exact w583BasePrime17 | exact w583BasePrime29 | exact w583BasePrime79
  · decide +kernel
private theorem w583BasePrime490685673581 : Nat.Prime 490685673581 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,1),(10499,1),(2336821,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w583BasePrime2 | exact w583BasePrime5 | exact w583BasePrime10499 | exact w583BasePrime2336821
  · decide +kernel
theorem w583PrimeP : w583P.Prime := w583BasePrime490685673581
theorem w583PrimeQ : w583Q.Prime :=
  prime_power_pocklington_fast w583P 287 w583Q 2 w583PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w583Window : intervalExcluded (w583N+1) w583U :=
  prime_power_adjacent_window w583P 286 w583Q w583N w583U 21 2
    w583PrimeP w583PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w583Complete : intervalExcluded 2 w583U :=
  intervalExcluded_join _ _ _ _ w582Complete w583Window (by decide +kernel)
theorem gap_at_least_three_w583 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w583U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w583Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w583PrimeQ
#print axioms w583Window
#print axioms gap_at_least_three_w583
end Erdos287
