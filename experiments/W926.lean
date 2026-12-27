module
public import W925
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w926P : Nat := 7638143
def w926H : Nat := w926P^497
def w926N : Nat := 2*w926H
def w926Q : Nat := w926N+1
def w926U : Nat := 13590*(w926N/5000)
private theorem w926BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w926BasePrime281 : Nat.Prime 281 := by norm_num
private theorem w926BasePrime13591 : Nat.Prime 13591 := by norm_num
private theorem w926BasePrime7638143 : Nat.Prime 7638143 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(281,1),(13591,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w926BasePrime2 | exact w926BasePrime281 | exact w926BasePrime13591
  · decide +kernel
theorem w926PrimeP : w926P.Prime := w926BasePrime7638143
theorem w926PrimeQ : w926Q.Prime :=
  prime_power_pocklington_fast w926P 497 w926Q 2 w926PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w926Window : intervalExcluded (w926N+1) w926U :=
  prime_power_adjacent_window w926P 496 w926Q w926N w926U 5 2
    w926PrimeP w926PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w926Complete : intervalExcluded 2 w926U :=
  intervalExcluded_join _ _ _ _ w925Complete w926Window (by decide +kernel)
theorem gap_at_least_three_w926 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w926U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w926Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w926PrimeQ
#print axioms w926Window
#print axioms gap_at_least_three_w926
end Erdos287
