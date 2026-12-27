module
public import W998
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w999P : Nat := 6901475891
def w999H : Nat := w999P^349
def w999N : Nat := 6*w999H
def w999Q : Nat := w999N+1
def w999U : Nat := 13590*(w999N/5000)
private theorem w999BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w999BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w999BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w999BasePrime983 : Nat.Prime 983 := by norm_num
private theorem w999BasePrime41299 : Nat.Prime 41299 := by norm_num
private theorem w999BasePrime6901475891 : Nat.Prime 6901475891 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,1),(5,1),(17,1),(983,1),(41299,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w999BasePrime2 | exact w999BasePrime5 | exact w999BasePrime17 | exact w999BasePrime983 | exact w999BasePrime41299
  · decide +kernel
theorem w999PrimeP : w999P.Prime := w999BasePrime6901475891
theorem w999PrimeQ : w999Q.Prime :=
  prime_power_pocklington_fast w999P 349 w999Q 2 w999PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w999Window : intervalExcluded (w999N+1) w999U :=
  prime_power_adjacent_window w999P 348 w999Q w999N w999U 16 2
    w999PrimeP w999PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w999Complete : intervalExcluded 2 w999U :=
  intervalExcluded_join _ _ _ _ w998Complete w999Window (by decide +kernel)
theorem gap_at_least_three_w999 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w999U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w999Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w999PrimeQ
#print axioms w999Window
#print axioms gap_at_least_three_w999
end Erdos287
