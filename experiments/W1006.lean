module
public import W1005
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1006P : Nat := 5610541
def w1006H : Nat := w1006P^509
def w1006N : Nat := 6*w1006H
def w1006Q : Nat := w1006N+1
def w1006U : Nat := 13590*(w1006N/5000)
private theorem w1006BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1006BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1006BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1006BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1006BasePrime7193 : Nat.Prime 7193 := by norm_num
private theorem w1006BasePrime5610541 : Nat.Prime 5610541 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,1),(5,1),(13,1),(7193,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1006BasePrime2 | exact w1006BasePrime3 | exact w1006BasePrime5 | exact w1006BasePrime13 | exact w1006BasePrime7193
  · decide +kernel
theorem w1006PrimeP : w1006P.Prime := w1006BasePrime5610541
theorem w1006PrimeQ : w1006Q.Prime :=
  prime_power_pocklington_fast w1006P 509 w1006Q 2 w1006PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1006Window : intervalExcluded (w1006N+1) w1006U :=
  prime_power_adjacent_window w1006P 508 w1006Q w1006N w1006U 16 2
    w1006PrimeP w1006PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1006Complete : intervalExcluded 2 w1006U :=
  intervalExcluded_join _ _ _ _ w1005Complete w1006Window (by decide +kernel)
theorem gap_at_least_three_w1006 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1006U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1006Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1006PrimeQ
#print axioms w1006Window
#print axioms gap_at_least_three_w1006
end Erdos287
