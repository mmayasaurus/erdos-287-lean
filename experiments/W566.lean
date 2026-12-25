module
public import W565
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w566P : Nat := 8181841
def w566H : Nat := w566P^485
def w566N : Nat := 6*w566H
def w566Q : Nat := w566N+1
def w566U : Nat := 13590*(w566N/5000)
private theorem w566BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w566BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w566BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w566BasePrime73 : Nat.Prime 73 := by norm_num
private theorem w566BasePrime467 : Nat.Prime 467 := by norm_num
private theorem w566BasePrime8181841 : Nat.Prime 8181841 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,4),(3,1),(5,1),(73,1),(467,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w566BasePrime2 | exact w566BasePrime3 | exact w566BasePrime5 | exact w566BasePrime73 | exact w566BasePrime467
  · decide +kernel
theorem w566PrimeP : w566P.Prime := w566BasePrime8181841
theorem w566PrimeQ : w566Q.Prime :=
  prime_power_pocklington_fast w566P 485 w566Q 2 w566PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w566Window : intervalExcluded (w566N+1) w566U :=
  prime_power_adjacent_window w566P 484 w566Q w566N w566U 16 2
    w566PrimeP w566PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w566Complete : intervalExcluded 2 w566U :=
  intervalExcluded_join _ _ _ _ w565Complete w566Window (by decide +kernel)
theorem gap_at_least_three_w566 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w566U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w566Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w566PrimeQ
#print axioms w566Window
#print axioms gap_at_least_three_w566
end Erdos287
