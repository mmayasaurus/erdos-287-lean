module
public import W459
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w460P : Nat := 1702577
def w460H : Nat := w460P^535
def w460N : Nat := 2*w460H
def w460Q : Nat := w460N+1
def w460U : Nat := 13590*(w460N/5000)
private theorem w460BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w460BasePrime106411 : Nat.Prime 106411 := by norm_num
private theorem w460BasePrime1702577 : Nat.Prime 1702577 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(106411,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w460BasePrime2 | exact w460BasePrime106411
  · decide +kernel
theorem w460PrimeP : w460P.Prime := w460BasePrime1702577
theorem w460PrimeQ : w460Q.Prime :=
  prime_power_pocklington_fast w460P 535 w460Q 2 w460PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w460Window : intervalExcluded (w460N+1) w460U :=
  prime_power_adjacent_window w460P 534 w460Q w460N w460U 5 2
    w460PrimeP w460PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w460Complete : intervalExcluded 2 w460U :=
  intervalExcluded_join _ _ _ _ w459Complete w460Window (by decide +kernel)
theorem gap_at_least_three_w460 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w460U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w460Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w460PrimeQ
#print axioms w460Window
#print axioms gap_at_least_three_w460
end Erdos287
