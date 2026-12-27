module
public import W939
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w940P : Nat := 4997891
def w940H : Nat := w940P^511
def w940N : Nat := 6*w940H
def w940Q : Nat := w940N+1
def w940U : Nat := 13590*(w940N/5000)
private theorem w940BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w940BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w940BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w940BasePrime59 : Nat.Prime 59 := by norm_num
private theorem w940BasePrime197 : Nat.Prime 197 := by norm_num
private theorem w940BasePrime4997891 : Nat.Prime 4997891 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(43,1),(59,1),(197,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w940BasePrime2 | exact w940BasePrime5 | exact w940BasePrime43 | exact w940BasePrime59 | exact w940BasePrime197
  · decide +kernel
theorem w940PrimeP : w940P.Prime := w940BasePrime4997891
theorem w940PrimeQ : w940Q.Prime :=
  prime_power_pocklington_fast w940P 511 w940Q 2 w940PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w940Window : intervalExcluded (w940N+1) w940U :=
  prime_power_adjacent_window w940P 510 w940Q w940N w940U 16 2
    w940PrimeP w940PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w940Complete : intervalExcluded 2 w940U :=
  intervalExcluded_join _ _ _ _ w939Complete w940Window (by decide +kernel)
theorem gap_at_least_three_w940 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w940U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w940Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w940PrimeQ
#print axioms w940Window
#print axioms gap_at_least_three_w940
end Erdos287
