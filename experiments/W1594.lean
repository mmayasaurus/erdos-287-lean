module
public import W1593
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1594P : Nat := 927114102133
def w1594H : Nat := w1594P^296
def w1594N : Nat := 6*w1594H
def w1594Q : Nat := w1594N+1
def w1594U : Nat := 13590*(w1594N/5000)
private theorem w1594BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1594BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1594BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1594BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w1594BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w1594BasePrime171053 : Nat.Prime 171053 := by norm_num
private theorem w1594BasePrime77259508511 : Nat.Prime 77259508511 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=31) (factorization:=[(2,1),(5,1),(31,2),(47,1),(171053,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1594BasePrime2 | exact w1594BasePrime5 | exact w1594BasePrime31 | exact w1594BasePrime47 | exact w1594BasePrime171053
  · decide +kernel
private theorem w1594BasePrime927114102133 : Nat.Prime 927114102133 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(77259508511,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1594BasePrime2 | exact w1594BasePrime3 | exact w1594BasePrime77259508511
  · decide +kernel
theorem w1594PrimeP : w1594P.Prime := w1594BasePrime927114102133
theorem w1594PrimeQ : w1594Q.Prime :=
  prime_power_pocklington_fast w1594P 296 w1594Q 2 w1594PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1594Window : intervalExcluded (w1594N+1) w1594U :=
  prime_power_adjacent_window w1594P 295 w1594Q w1594N w1594U 16 2
    w1594PrimeP w1594PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1594Complete : intervalExcluded 2 w1594U :=
  intervalExcluded_join _ _ _ _ w1593Complete w1594Window (by decide +kernel)
theorem gap_at_least_three_w1594 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1594U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1594Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1594PrimeQ
#print axioms w1594Window
#print axioms gap_at_least_three_w1594
end Erdos287
