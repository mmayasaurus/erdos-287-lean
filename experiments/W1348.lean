module
public import W1347
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1348P : Nat := 2614177
def w1348H : Nat := w1348P^545
def w1348N : Nat := 4*w1348H
def w1348Q : Nat := w1348N+1
def w1348U : Nat := 13590*(w1348N/5000)
private theorem w1348BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1348BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1348BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1348BasePrime313 : Nat.Prime 313 := by norm_num
private theorem w1348BasePrime2614177 : Nat.Prime 2614177 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,5),(3,2),(29,1),(313,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1348BasePrime2 | exact w1348BasePrime3 | exact w1348BasePrime29 | exact w1348BasePrime313
  · decide +kernel
theorem w1348PrimeP : w1348P.Prime := w1348BasePrime2614177
theorem w1348PrimeQ : w1348Q.Prime :=
  prime_power_pocklington_fast w1348P 545 w1348Q 2 w1348PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1348Window : intervalExcluded (w1348N+1) w1348U :=
  prime_power_adjacent_window w1348P 544 w1348Q w1348N w1348U 10 2
    w1348PrimeP w1348PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1348Complete : intervalExcluded 2 w1348U :=
  intervalExcluded_join _ _ _ _ w1347Complete w1348Window (by decide +kernel)
theorem gap_at_least_three_w1348 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1348U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1348Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1348PrimeQ
#print axioms w1348Window
#print axioms gap_at_least_three_w1348
end Erdos287
