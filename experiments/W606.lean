module
public import W605
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w606P : Nat := 738266535109
def w606H : Nat := w606P^283
def w606N : Nat := 10*w606H
def w606Q : Nat := w606N+1
def w606U : Nat := 13590*(w606N/5000)
private theorem w606BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w606BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w606BasePrime107 : Nat.Prime 107 := by norm_num
private theorem w606BasePrime1061 : Nat.Prime 1061 := by norm_num
private theorem w606BasePrime20071 : Nat.Prime 20071 := by norm_num
private theorem w606BasePrime738266535109 : Nat.Prime 738266535109 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,4),(107,1),(1061,1),(20071,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w606BasePrime2 | exact w606BasePrime3 | exact w606BasePrime107 | exact w606BasePrime1061 | exact w606BasePrime20071
  · decide +kernel
theorem w606PrimeP : w606P.Prime := w606BasePrime738266535109
theorem w606PrimeQ : w606Q.Prime :=
  prime_power_pocklington_fast w606P 283 w606Q 2 w606PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w606Window : intervalExcluded (w606N+1) w606U :=
  prime_power_adjacent_window w606P 282 w606Q w606N w606U 27 2
    w606PrimeP w606PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w606Complete : intervalExcluded 2 w606U :=
  intervalExcluded_join _ _ _ _ w605Complete w606Window (by decide +kernel)
theorem gap_at_least_three_w606 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w606U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w606Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w606PrimeQ
#print axioms w606Window
#print axioms gap_at_least_three_w606
end Erdos287
