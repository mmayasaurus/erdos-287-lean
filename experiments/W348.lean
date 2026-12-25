module
public import W347
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w348P : Nat := 3992880751583
def w348H : Nat := w348P^263
def w348N : Nat := 8*w348H
def w348Q : Nat := w348N+1
def w348U : Nat := 13590*(w348N/5000)
private theorem w348BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w348BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w348BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w348BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w348BasePrime181 : Nat.Prime 181 := by norm_num
private theorem w348BasePrime1123 : Nat.Prime 1123 := by norm_num
private theorem w348BasePrime3252209 : Nat.Prime 3252209 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(181,1),(1123,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w348BasePrime2 | exact w348BasePrime181 | exact w348BasePrime1123
  · decide +kernel
private theorem w348BasePrime6504419 : Nat.Prime 6504419 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3252209,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w348BasePrime2 | exact w348BasePrime3252209
  · decide +kernel
private theorem w348BasePrime78053029 : Nat.Prime 78053029 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,1),(6504419,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w348BasePrime2 | exact w348BasePrime3 | exact w348BasePrime6504419
  · decide +kernel
private theorem w348BasePrime68842771579 : Nat.Prime 68842771579 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(3,2),(7,2),(78053029,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w348BasePrime2 | exact w348BasePrime3 | exact w348BasePrime7 | exact w348BasePrime78053029
  · decide +kernel
private theorem w348BasePrime3992880751583 : Nat.Prime 3992880751583 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(29,1),(68842771579,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w348BasePrime2 | exact w348BasePrime29 | exact w348BasePrime68842771579
  · decide +kernel
theorem w348PrimeP : w348P.Prime := w348BasePrime3992880751583
theorem w348PrimeQ : w348Q.Prime :=
  prime_power_pocklington_fast w348P 263 w348Q 2 w348PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w348Window : intervalExcluded (w348N+1) w348U :=
  prime_power_adjacent_window w348P 262 w348Q w348N w348U 21 2
    w348PrimeP w348PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w348Complete : intervalExcluded 2 w348U :=
  intervalExcluded_join _ _ _ _ w347Complete w348Window (by decide +kernel)
theorem gap_at_least_three_w348 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w348U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w348Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w348PrimeQ
#print axioms w348Window
#print axioms gap_at_least_three_w348
end Erdos287
