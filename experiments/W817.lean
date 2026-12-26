module
public import W816
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w817P : Nat := 11653627
def w817H : Nat := w817P^481
def w817N : Nat := 6*w817H
def w817Q : Nat := w817N+1
def w817U : Nat := 13590*(w817N/5000)
private theorem w817BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w817BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w817BasePrime103 : Nat.Prime 103 := by norm_num
private theorem w817BasePrime109 : Nat.Prime 109 := by norm_num
private theorem w817BasePrime173 : Nat.Prime 173 := by norm_num
private theorem w817BasePrime11653627 : Nat.Prime 11653627 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(3,1),(103,1),(109,1),(173,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w817BasePrime2 | exact w817BasePrime3 | exact w817BasePrime103 | exact w817BasePrime109 | exact w817BasePrime173
  · decide +kernel
theorem w817PrimeP : w817P.Prime := w817BasePrime11653627
theorem w817PrimeQ : w817Q.Prime :=
  prime_power_pocklington_fast w817P 481 w817Q 2 w817PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w817Window : intervalExcluded (w817N+1) w817U :=
  prime_power_adjacent_window w817P 480 w817Q w817N w817U 16 2
    w817PrimeP w817PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w817Complete : intervalExcluded 2 w817U :=
  intervalExcluded_join _ _ _ _ w816Complete w817Window (by decide +kernel)
theorem gap_at_least_three_w817 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w817U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w817Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w817PrimeQ
#print axioms w817Window
#print axioms gap_at_least_three_w817
end Erdos287
