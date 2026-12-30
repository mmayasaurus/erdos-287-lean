module
public import W1317
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1318P : Nat := 1175628101
def w1318H : Nat := w1318P^385
def w1318N : Nat := 6*w1318H
def w1318Q : Nat := w1318N+1
def w1318U : Nat := 13590*(w1318N/5000)
private theorem w1318BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1318BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1318BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w1318BasePrime59 : Nat.Prime 59 := by norm_num
private theorem w1318BasePrime6871 : Nat.Prime 6871 := by norm_num
private theorem w1318BasePrime1175628101 : Nat.Prime 1175628101 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(5,2),(29,1),(59,1),(6871,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1318BasePrime2 | exact w1318BasePrime5 | exact w1318BasePrime29 | exact w1318BasePrime59 | exact w1318BasePrime6871
  · decide +kernel
theorem w1318PrimeP : w1318P.Prime := w1318BasePrime1175628101
theorem w1318PrimeQ : w1318Q.Prime :=
  prime_power_pocklington_fast w1318P 385 w1318Q 2 w1318PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1318Window : intervalExcluded (w1318N+1) w1318U :=
  prime_power_adjacent_window w1318P 384 w1318Q w1318N w1318U 16 2
    w1318PrimeP w1318PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1318Complete : intervalExcluded 2 w1318U :=
  intervalExcluded_join _ _ _ _ w1317Complete w1318Window (by decide +kernel)
theorem gap_at_least_three_w1318 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1318U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1318Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1318PrimeQ
#print axioms w1318Window
#print axioms gap_at_least_three_w1318
end Erdos287
