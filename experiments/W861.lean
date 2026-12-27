module
public import W860
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w861P : Nat := 20189482050139
def w861H : Nat := w861P^256
def w861N : Nat := 6*w861H
def w861Q : Nat := w861N+1
def w861U : Nat := 13590*(w861N/5000)
private theorem w861BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w861BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w861BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w861BasePrime499 : Nat.Prime 499 := by norm_num
private theorem w861BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w861BasePrime704189 : Nat.Prime 704189 := by norm_num
private theorem w861BasePrime59151877 : Nat.Prime 59151877 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(7,1),(704189,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w861BasePrime2 | exact w861BasePrime3 | exact w861BasePrime7 | exact w861BasePrime704189
  · decide +kernel
private theorem w861BasePrime3364913675023 : Nat.Prime 3364913675023 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(19,1),(499,1),(59151877,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w861BasePrime2 | exact w861BasePrime3 | exact w861BasePrime19 | exact w861BasePrime499 | exact w861BasePrime59151877
  · decide +kernel
private theorem w861BasePrime20189482050139 : Nat.Prime 20189482050139 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(3364913675023,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w861BasePrime2 | exact w861BasePrime3 | exact w861BasePrime3364913675023
  · decide +kernel
theorem w861PrimeP : w861P.Prime := w861BasePrime20189482050139
theorem w861PrimeQ : w861Q.Prime :=
  prime_power_pocklington_fast w861P 256 w861Q 2 w861PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w861Window : intervalExcluded (w861N+1) w861U :=
  prime_power_adjacent_window w861P 255 w861Q w861N w861U 16 2
    w861PrimeP w861PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w861Complete : intervalExcluded 2 w861U :=
  intervalExcluded_join _ _ _ _ w860Complete w861Window (by decide +kernel)
theorem gap_at_least_three_w861 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w861U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w861Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w861PrimeQ
#print axioms w861Window
#print axioms gap_at_least_three_w861
end Erdos287
