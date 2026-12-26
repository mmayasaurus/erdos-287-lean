module
public import W772
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w773P : Nat := 4843828043
def w773H : Nat := w773P^350
def w773N : Nat := 4*w773H
def w773Q : Nat := w773N+1
def w773U : Nat := 13590*(w773N/5000)
private theorem w773BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w773BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w773BasePrime83 : Nat.Prime 83 := by norm_num
private theorem w773BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w773BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w773BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w773BasePrime389 : Nat.Prime 389 := by norm_num
private theorem w773BasePrime1535773 : Nat.Prime 1535773 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(7,1),(47,1),(389,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w773BasePrime2 | exact w773BasePrime3 | exact w773BasePrime7 | exact w773BasePrime47 | exact w773BasePrime389
  · decide +kernel
private theorem w773BasePrime4843828043 : Nat.Prime 4843828043 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(19,1),(83,1),(1535773,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w773BasePrime2 | exact w773BasePrime19 | exact w773BasePrime83 | exact w773BasePrime1535773
  · decide +kernel
theorem w773PrimeP : w773P.Prime := w773BasePrime4843828043
theorem w773PrimeQ : w773Q.Prime :=
  prime_power_pocklington_fast w773P 350 w773Q 2 w773PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w773Window : intervalExcluded (w773N+1) w773U :=
  prime_power_adjacent_window w773P 349 w773Q w773N w773U 10 2
    w773PrimeP w773PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w773Complete : intervalExcluded 2 w773U :=
  intervalExcluded_join _ _ _ _ w772Complete w773Window (by decide +kernel)
theorem gap_at_least_three_w773 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w773U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w773Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w773PrimeQ
#print axioms w773Window
#print axioms gap_at_least_three_w773
end Erdos287
