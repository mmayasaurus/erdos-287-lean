module
public import W730
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w731P : Nat := 293146011787
def w731H : Nat := w731P^295
def w731N : Nat := 4*w731H
def w731Q : Nat := w731N+1
def w731U : Nat := 13590*(w731N/5000)
private theorem w731BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w731BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w731BasePrime240433 : Nat.Prime 240433 := by norm_num
private theorem w731BasePrime203207 : Nat.Prime 203207 := by norm_num
private theorem w731BasePrime293146011787 : Nat.Prime 293146011787 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(240433,1),(203207,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w731BasePrime2 | exact w731BasePrime3 | exact w731BasePrime240433 | exact w731BasePrime203207
  · decide +kernel
theorem w731PrimeP : w731P.Prime := w731BasePrime293146011787
theorem w731PrimeQ : w731Q.Prime :=
  prime_power_pocklington_fast w731P 295 w731Q 2 w731PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w731Window : intervalExcluded (w731N+1) w731U :=
  prime_power_adjacent_window w731P 294 w731Q w731N w731U 10 2
    w731PrimeP w731PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w731Complete : intervalExcluded 2 w731U :=
  intervalExcluded_join _ _ _ _ w730Complete w731Window (by decide +kernel)
theorem gap_at_least_three_w731 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w731U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w731Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w731PrimeQ
#print axioms w731Window
#print axioms gap_at_least_three_w731
end Erdos287
