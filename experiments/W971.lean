module
public import W970
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w971P : Nat := 175022148463
def w971H : Nat := w971P^305
def w971N : Nat := 4*w971H
def w971Q : Nat := w971N+1
def w971U : Nat := 13590*(w971N/5000)
private theorem w971BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w971BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w971BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w971BasePrime97 : Nat.Prime 97 := by norm_num
private theorem w971BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w971BasePrime183593 : Nat.Prime 183593 := by norm_num
private theorem w971BasePrime42960763 : Nat.Prime 42960763 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(13,1),(183593,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w971BasePrime2 | exact w971BasePrime3 | exact w971BasePrime13 | exact w971BasePrime183593
  · decide +kernel
private theorem w971BasePrime175022148463 : Nat.Prime 175022148463 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(7,1),(97,1),(42960763,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w971BasePrime2 | exact w971BasePrime3 | exact w971BasePrime7 | exact w971BasePrime97 | exact w971BasePrime42960763
  · decide +kernel
theorem w971PrimeP : w971P.Prime := w971BasePrime175022148463
theorem w971PrimeQ : w971Q.Prime :=
  prime_power_pocklington_fast w971P 305 w971Q 2 w971PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w971Window : intervalExcluded (w971N+1) w971U :=
  prime_power_adjacent_window w971P 304 w971Q w971N w971U 10 2
    w971PrimeP w971PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w971Complete : intervalExcluded 2 w971U :=
  intervalExcluded_join _ _ _ _ w970Complete w971Window (by decide +kernel)
theorem gap_at_least_three_w971 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w971U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w971Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w971PrimeQ
#print axioms w971Window
#print axioms gap_at_least_three_w971
end Erdos287
