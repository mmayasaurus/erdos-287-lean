module
public import W323
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w325P : Nat := 2379259
def w325H : Nat := w325P^519
def w325N : Nat := 4*w325H
def w325Q : Nat := w325N+1
def w325U : Nat := 13590*(w325N/5000)
private theorem w325BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w325BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w325BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w325BasePrime23 : Nat.Prime 23 := by norm_num
private theorem w325BasePrime821 : Nat.Prime 821 := by norm_num
private theorem w325BasePrime2379259 : Nat.Prime 2379259 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(7,1),(23,1),(821,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w325BasePrime2 | exact w325BasePrime3 | exact w325BasePrime7 | exact w325BasePrime23 | exact w325BasePrime821
  · decide +kernel
theorem w325PrimeP : w325P.Prime := w325BasePrime2379259
theorem w325PrimeQ : w325Q.Prime :=
  prime_power_pocklington_fast w325P 519 w325Q 2 w325PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w325Window : intervalExcluded (w325N+1) w325U :=
  prime_power_adjacent_window w325P 518 w325Q w325N w325U 10 2
    w325PrimeP w325PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w325Complete : intervalExcluded 2 w325U :=
  intervalExcluded_join _ _ _ _ w323Complete w325Window (by decide +kernel)
theorem gap_at_least_three_w325 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w325U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w325Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w325PrimeQ
#print axioms w325Window
#print axioms gap_at_least_three_w325
end Erdos287
