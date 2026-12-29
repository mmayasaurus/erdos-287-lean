module
public import W1242
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1243P : Nat := 73278968356903
def w1243H : Nat := w1243P^251
def w1243N : Nat := 4*w1243H
def w1243Q : Nat := w1243N+1
def w1243U : Nat := 13590*(w1243N/5000)
private theorem w1243BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1243BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1243BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1243BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1243BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1243BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1243BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1243BasePrime167 : Nat.Prime 167 := by norm_num
private theorem w1243BasePrime173 : Nat.Prime 173 := by norm_num
private theorem w1243BasePrime739 : Nat.Prime 739 := by norm_num
private theorem w1243BasePrime73278968356903 : Nat.Prime 73278968356903 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=23) (factorization:=[(2,1),(3,1),(7,1),(11,1),(17,1),(19,1),(23,1),(167,1),(173,1),(739,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w1243BasePrime2 | exact w1243BasePrime3 | exact w1243BasePrime7 | exact w1243BasePrime11 | exact w1243BasePrime17 | exact w1243BasePrime19 | exact w1243BasePrime23 | exact w1243BasePrime167 | exact w1243BasePrime173 | exact w1243BasePrime739
  · decide +kernel
theorem w1243PrimeP : w1243P.Prime := w1243BasePrime73278968356903
theorem w1243PrimeQ : w1243Q.Prime :=
  prime_power_pocklington_fast w1243P 251 w1243Q 2 w1243PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1243Window : intervalExcluded (w1243N+1) w1243U :=
  prime_power_adjacent_window w1243P 250 w1243Q w1243N w1243U 10 2
    w1243PrimeP w1243PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1243Complete : intervalExcluded 2 w1243U :=
  intervalExcluded_join _ _ _ _ w1242Complete w1243Window (by decide +kernel)
theorem gap_at_least_three_w1243 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1243U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1243Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1243PrimeQ
#print axioms w1243Window
#print axioms gap_at_least_three_w1243
end Erdos287
