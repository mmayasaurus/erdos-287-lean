module
public import W740
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w741P : Nat := 208405138343
def w741H : Nat := w741P^299
def w741N : Nat := 6*w741H
def w741Q : Nat := w741N+1
def w741U : Nat := 13590*(w741N/5000)
private theorem w741BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w741BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w741BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w741BasePrime6047 : Nat.Prime 6047 := by norm_num
private theorem w741BasePrime246173 : Nat.Prime 246173 := by norm_num
private theorem w741BasePrime104202569171 : Nat.Prime 104202569171 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(7,1),(6047,1),(246173,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w741BasePrime2 | exact w741BasePrime5 | exact w741BasePrime7 | exact w741BasePrime6047 | exact w741BasePrime246173
  · decide +kernel
private theorem w741BasePrime208405138343 : Nat.Prime 208405138343 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(104202569171,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w741BasePrime2 | exact w741BasePrime104202569171
  · decide +kernel
theorem w741PrimeP : w741P.Prime := w741BasePrime208405138343
theorem w741PrimeQ : w741Q.Prime :=
  prime_power_pocklington_fast w741P 299 w741Q 2 w741PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w741Window : intervalExcluded (w741N+1) w741U :=
  prime_power_adjacent_window w741P 298 w741Q w741N w741U 16 2
    w741PrimeP w741PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w741Complete : intervalExcluded 2 w741U :=
  intervalExcluded_join _ _ _ _ w740Complete w741Window (by decide +kernel)
theorem gap_at_least_three_w741 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w741U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w741Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w741PrimeQ
#print axioms w741Window
#print axioms gap_at_least_three_w741
end Erdos287
