module
public import W467
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w468P : Nat := 286638105883
def w468H : Nat := w468P^291
def w468N : Nat := 6*w468H
def w468Q : Nat := w468N+1
def w468U : Nat := 13590*(w468N/5000)
private theorem w468BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w468BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w468BasePrime449 : Nat.Prime 449 := by norm_num
private theorem w468BasePrime797 : Nat.Prime 797 := by norm_num
private theorem w468BasePrime133499 : Nat.Prime 133499 := by norm_num
private theorem w468BasePrime286638105883 : Nat.Prime 286638105883 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(449,1),(797,1),(133499,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w468BasePrime2 | exact w468BasePrime3 | exact w468BasePrime449 | exact w468BasePrime797 | exact w468BasePrime133499
  · decide +kernel
theorem w468PrimeP : w468P.Prime := w468BasePrime286638105883
theorem w468PrimeQ : w468Q.Prime :=
  prime_power_pocklington_fast w468P 291 w468Q 2 w468PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w468Window : intervalExcluded (w468N+1) w468U :=
  prime_power_adjacent_window w468P 290 w468Q w468N w468U 16 2
    w468PrimeP w468PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w468Complete : intervalExcluded 2 w468U :=
  intervalExcluded_join _ _ _ _ w467Complete w468Window (by decide +kernel)
theorem gap_at_least_three_w468 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w468U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w468Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w468PrimeQ
#print axioms w468Window
#print axioms gap_at_least_three_w468
end Erdos287
