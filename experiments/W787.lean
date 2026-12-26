module
public import W786
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w787P : Nat := 4919453993
def w787H : Nat := w787P^350
def w787N : Nat := 4*w787H
def w787Q : Nat := w787N+1
def w787U : Nat := 13590*(w787N/5000)
private theorem w787BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w787BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w787BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w787BasePrime722599 : Nat.Prime 722599 := by norm_num
private theorem w787BasePrime4919453993 : Nat.Prime 4919453993 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(23,1),(37,1),(722599,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w787BasePrime2 | exact w787BasePrime23 | exact w787BasePrime37 | exact w787BasePrime722599
  · decide +kernel
theorem w787PrimeP : w787P.Prime := w787BasePrime4919453993
theorem w787PrimeQ : w787Q.Prime :=
  prime_power_pocklington_fast w787P 350 w787Q 2 w787PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w787Window : intervalExcluded (w787N+1) w787U :=
  prime_power_adjacent_window w787P 349 w787Q w787N w787U 10 2
    w787PrimeP w787PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w787Complete : intervalExcluded 2 w787U :=
  intervalExcluded_join _ _ _ _ w786Complete w787Window (by decide +kernel)
theorem gap_at_least_three_w787 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w787U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w787Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w787PrimeQ
#print axioms w787Window
#print axioms gap_at_least_three_w787
end Erdos287
