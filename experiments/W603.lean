module
public import W602
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w603P : Nat := 4900187
def w603H : Nat := w603P^502
def w603N : Nat := 4*w603H
def w603Q : Nat := w603N+1
def w603U : Nat := 13590*(w603N/5000)
private theorem w603BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w603BasePrime59 : Nat.Prime 59 := by norm_num
private theorem w603BasePrime131 : Nat.Prime 131 := by norm_num
private theorem w603BasePrime317 : Nat.Prime 317 := by norm_num
private theorem w603BasePrime4900187 : Nat.Prime 4900187 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(59,1),(131,1),(317,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w603BasePrime2 | exact w603BasePrime59 | exact w603BasePrime131 | exact w603BasePrime317
  · decide +kernel
theorem w603PrimeP : w603P.Prime := w603BasePrime4900187
theorem w603PrimeQ : w603Q.Prime :=
  prime_power_pocklington_fast w603P 502 w603Q 2 w603PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w603Window : intervalExcluded (w603N+1) w603U :=
  prime_power_adjacent_window w603P 501 w603Q w603N w603U 10 2
    w603PrimeP w603PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w603Complete : intervalExcluded 2 w603U :=
  intervalExcluded_join _ _ _ _ w602Complete w603Window (by decide +kernel)
theorem gap_at_least_three_w603 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w603U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w603Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w603PrimeQ
#print axioms w603Window
#print axioms gap_at_least_three_w603
end Erdos287
