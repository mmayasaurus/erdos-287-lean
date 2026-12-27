module
public import W990
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w991P : Nat := 1784250959
def w991H : Nat := w991P^371
def w991N : Nat := 8*w991H
def w991Q : Nat := w991N+1
def w991U : Nat := 13590*(w991N/5000)
private theorem w991BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w991BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w991BasePrime7213 : Nat.Prime 7213 := by norm_num
private theorem w991BasePrime17669 : Nat.Prime 17669 := by norm_num
private theorem w991BasePrime1784250959 : Nat.Prime 1784250959 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,1),(7,1),(7213,1),(17669,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w991BasePrime2 | exact w991BasePrime7 | exact w991BasePrime7213 | exact w991BasePrime17669
  · decide +kernel
theorem w991PrimeP : w991P.Prime := w991BasePrime1784250959
theorem w991PrimeQ : w991Q.Prime :=
  prime_power_pocklington_fast w991P 371 w991Q 2 w991PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w991Window : intervalExcluded (w991N+1) w991U :=
  prime_power_adjacent_window w991P 370 w991Q w991N w991U 21 2
    w991PrimeP w991PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w991Complete : intervalExcluded 2 w991U :=
  intervalExcluded_join _ _ _ _ w990Complete w991Window (by decide +kernel)
theorem gap_at_least_three_w991 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w991U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w991Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w991PrimeQ
#print axioms w991Window
#print axioms gap_at_least_three_w991
end Erdos287
