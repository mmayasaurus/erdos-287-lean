module
public import W1089
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1090P : Nat := 228814609
def w1090H : Nat := w1090P^413
def w1090N : Nat := 4*w1090H
def w1090Q : Nat := w1090N+1
def w1090U : Nat := 13590*(w1090N/5000)
private theorem w1090BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1090BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1090BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1090BasePrime433361 : Nat.Prime 433361 := by norm_num
private theorem w1090BasePrime228814609 : Nat.Prime 228814609 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=19) (factorization:=[(2,4),(3,1),(11,1),(433361,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1090BasePrime2 | exact w1090BasePrime3 | exact w1090BasePrime11 | exact w1090BasePrime433361
  · decide +kernel
theorem w1090PrimeP : w1090P.Prime := w1090BasePrime228814609
theorem w1090PrimeQ : w1090Q.Prime :=
  prime_power_pocklington_fast w1090P 413 w1090Q 2 w1090PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1090Window : intervalExcluded (w1090N+1) w1090U :=
  prime_power_adjacent_window w1090P 412 w1090Q w1090N w1090U 10 2
    w1090PrimeP w1090PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1090Complete : intervalExcluded 2 w1090U :=
  intervalExcluded_join _ _ _ _ w1089Complete w1090Window (by decide +kernel)
theorem gap_at_least_three_w1090 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1090U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1090Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1090PrimeQ
#print axioms w1090Window
#print axioms gap_at_least_three_w1090
end Erdos287
