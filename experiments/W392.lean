module
public import W391
public import CompanionPair
public import ReversePowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w392P : Nat := 548246361577
def w392H : Nat := w392P^283
def w392N : Nat := 6*w392H
def w392Q : Nat := w392N-1
def w392U : Nat := 13590*(w392Q/5000)
private theorem w392BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w392BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w392BasePrime641 : Nat.Prime 641 := by norm_num
private theorem w392BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w392BasePrime229 : Nat.Prime 229 := by norm_num
private theorem w392BasePrime701 : Nat.Prime 701 := by norm_num
private theorem w392BasePrime35637439 : Nat.Prime 35637439 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(37,1),(229,1),(701,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w392BasePrime2 | exact w392BasePrime3 | exact w392BasePrime37 | exact w392BasePrime229 | exact w392BasePrime701
  · decide +kernel
private theorem w392BasePrime548246361577 : Nat.Prime 548246361577 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,3),(3,1),(641,1),(35637439,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w392BasePrime2 | exact w392BasePrime3 | exact w392BasePrime641 | exact w392BasePrime35637439
  · decide +kernel
theorem w392PrimeP : w392P.Prime := w392BasePrime548246361577
theorem w392PrimeQ : w392Q.Prime :=
  companion_pair_pocklington w392P 283 w392Q w392N 3 11040 w392PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w392Window : intervalExcluded (w392Q+1) w392U :=
  prime_power_adjacent_window_both w392Q 0 w392P 282 w392Q w392U 2 16
    w392PrimeQ w392PrimeP (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w392Complete : intervalExcluded 2 w392U :=
  intervalExcluded_join _ _ _ _ w391Complete w392Window (by decide +kernel)
theorem gap_at_least_three_w392 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w392U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w392Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w392PrimeQ
#print axioms w392Window
#print axioms gap_at_least_three_w392
end Erdos287
