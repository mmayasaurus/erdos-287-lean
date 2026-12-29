module
public import W1290
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1291P : Nat := 118540644059
def w1291H : Nat := w1291P^315
def w1291N : Nat := 2*w1291H
def w1291Q : Nat := w1291N+1
def w1291U : Nat := 13590*(w1291N/5000)
private theorem w1291BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1291BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w1291BasePrime769 : Nat.Prime 769 := by norm_num
private theorem w1291BasePrime1249 : Nat.Prime 1249 := by norm_num
private theorem w1291BasePrime2683 : Nat.Prime 2683 := by norm_num
private theorem w1291BasePrime118540644059 : Nat.Prime 118540644059 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(23,1),(769,1),(1249,1),(2683,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1291BasePrime2 | exact w1291BasePrime23 | exact w1291BasePrime769 | exact w1291BasePrime1249 | exact w1291BasePrime2683
  · decide +kernel
theorem w1291PrimeP : w1291P.Prime := w1291BasePrime118540644059
theorem w1291PrimeQ : w1291Q.Prime :=
  prime_power_pocklington_fast w1291P 315 w1291Q 2 w1291PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1291Window : intervalExcluded (w1291N+1) w1291U :=
  prime_power_adjacent_window w1291P 314 w1291Q w1291N w1291U 5 2
    w1291PrimeP w1291PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1291Complete : intervalExcluded 2 w1291U :=
  intervalExcluded_join _ _ _ _ w1290Complete w1291Window (by decide +kernel)
theorem gap_at_least_three_w1291 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1291U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1291Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1291PrimeQ
#print axioms w1291Window
#print axioms gap_at_least_three_w1291
end Erdos287
