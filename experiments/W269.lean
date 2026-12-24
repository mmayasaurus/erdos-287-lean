module
public import W268
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w269P : Nat := 3408351391
def w269H : Nat := w269P^346
def w269N : Nat := 6*w269H
def w269Q : Nat := w269N+1
def w269U : Nat := 13590*(w269N/5000)
private theorem w269BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w269BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w269BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w269BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w269BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w269BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w269BasePrime3787057 : Nat.Prime 3787057 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,4),(3,2),(7,1),(13,1),(17,2)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w269BasePrime2 | exact w269BasePrime3 | exact w269BasePrime7 | exact w269BasePrime13 | exact w269BasePrime17
  · decide +kernel
private theorem w269BasePrime37870571 : Nat.Prime 37870571 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(3787057,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w269BasePrime2 | exact w269BasePrime5 | exact w269BasePrime3787057
  · decide +kernel
private theorem w269BasePrime3408351391 : Nat.Prime 3408351391 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(5,1),(37870571,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w269BasePrime2 | exact w269BasePrime3 | exact w269BasePrime5 | exact w269BasePrime37870571
  · decide +kernel
theorem w269PrimeP : w269P.Prime := w269BasePrime3408351391
theorem w269PrimeQ : w269Q.Prime :=
  prime_power_pocklington_fast w269P 346 w269Q 2 w269PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w269Window : intervalExcluded (w269N+1) w269U :=
  prime_power_adjacent_window w269P 345 w269Q w269N w269U 16 2
    w269PrimeP w269PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w269Complete : intervalExcluded 2 w269U :=
  intervalExcluded_join _ _ _ _ w268Complete w269Window (by decide +kernel)
theorem gap_at_least_three_w269 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w269U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w269Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w269PrimeQ
#print axioms w269Window
#print axioms gap_at_least_three_w269
end Erdos287
