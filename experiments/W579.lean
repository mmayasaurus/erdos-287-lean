module
public import W578
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w579P : Nat := 5292167723
def w579H : Nat := w579P^345
def w579N : Nat := 6*w579H
def w579Q : Nat := w579N+1
def w579U : Nat := 13590*(w579N/5000)
private theorem w579BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w579BasePrime59 : Nat.Prime 59 := by norm_num
private theorem w579BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w579BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w579BasePrime103 : Nat.Prime 103 := by norm_num
private theorem w579BasePrime2341 : Nat.Prime 2341 := by norm_num
private theorem w579BasePrime44848879 : Nat.Prime 44848879 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(31,1),(103,1),(2341,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w579BasePrime2 | exact w579BasePrime3 | exact w579BasePrime31 | exact w579BasePrime103 | exact w579BasePrime2341
  · decide +kernel
private theorem w579BasePrime5292167723 : Nat.Prime 5292167723 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(59,1),(44848879,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w579BasePrime2 | exact w579BasePrime59 | exact w579BasePrime44848879
  · decide +kernel
theorem w579PrimeP : w579P.Prime := w579BasePrime5292167723
theorem w579PrimeQ : w579Q.Prime :=
  prime_power_pocklington_fast w579P 345 w579Q 2 w579PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w579Window : intervalExcluded (w579N+1) w579U :=
  prime_power_adjacent_window w579P 344 w579Q w579N w579U 16 2
    w579PrimeP w579PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w579Complete : intervalExcluded 2 w579U :=
  intervalExcluded_join _ _ _ _ w578Complete w579Window (by decide +kernel)
theorem gap_at_least_three_w579 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w579U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w579Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w579PrimeQ
#print axioms w579Window
#print axioms gap_at_least_three_w579
end Erdos287
