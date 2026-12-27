module
public import W878
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w879P : Nat := 2259735677579
def w879H : Nat := w879P^276
def w879N : Nat := 10*w879H
def w879Q : Nat := w879N+1
def w879U : Nat := 13590*(w879N/5000)
private theorem w879BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w879BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w879BasePrime2129 : Nat.Prime 2129 := by norm_num
private theorem w879BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w879BasePrime678649 : Nat.Prime 678649 := by norm_num
private theorem w879BasePrime23074067 : Nat.Prime 23074067 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(17,1),(678649,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w879BasePrime2 | exact w879BasePrime17 | exact w879BasePrime678649
  · decide +kernel
private theorem w879BasePrime2259735677579 : Nat.Prime 2259735677579 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(23,1),(2129,1),(23074067,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w879BasePrime2 | exact w879BasePrime23 | exact w879BasePrime2129 | exact w879BasePrime23074067
  · decide +kernel
theorem w879PrimeP : w879P.Prime := w879BasePrime2259735677579
theorem w879PrimeQ : w879Q.Prime :=
  prime_power_pocklington_fast w879P 276 w879Q 2 w879PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w879Window : intervalExcluded (w879N+1) w879U :=
  prime_power_adjacent_window w879P 275 w879Q w879N w879U 27 2
    w879PrimeP w879PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w879Complete : intervalExcluded 2 w879U :=
  intervalExcluded_join _ _ _ _ w878Complete w879Window (by decide +kernel)
theorem gap_at_least_three_w879 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w879U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w879Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w879PrimeQ
#print axioms w879Window
#print axioms gap_at_least_three_w879
end Erdos287
