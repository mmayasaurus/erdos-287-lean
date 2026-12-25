module
public import W389
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w390P : Nat := 166585981
def w390H : Nat := w390P^404
def w390N : Nat := 6*w390H
def w390Q : Nat := w390N+1
def w390U : Nat := 13590*(w390N/5000)
private theorem w390BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w390BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w390BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w390BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w390BasePrime83 : Nat.Prime 83 := by norm_num
private theorem w390BasePrime3041 : Nat.Prime 3041 := by norm_num
private theorem w390BasePrime166585981 : Nat.Prime 166585981 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(5,1),(11,1),(83,1),(3041,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w390BasePrime2 | exact w390BasePrime3 | exact w390BasePrime5 | exact w390BasePrime11 | exact w390BasePrime83 | exact w390BasePrime3041
  · decide +kernel
theorem w390PrimeP : w390P.Prime := w390BasePrime166585981
theorem w390PrimeQ : w390Q.Prime :=
  prime_power_pocklington_fast w390P 404 w390Q 2 w390PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w390Window : intervalExcluded (w390N+1) w390U :=
  prime_power_adjacent_window w390P 403 w390Q w390N w390U 16 2
    w390PrimeP w390PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w390Complete : intervalExcluded 2 w390U :=
  intervalExcluded_join _ _ _ _ w389Complete w390Window (by decide +kernel)
theorem gap_at_least_three_w390 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w390U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w390Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w390PrimeQ
#print axioms w390Window
#print axioms gap_at_least_three_w390
end Erdos287
