module
public import W1445
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1446P : Nat := 259153512011
def w1446H : Nat := w1446P^308
def w1446N : Nat := 6*w1446H
def w1446Q : Nat := w1446N+1
def w1446U : Nat := 13590*(w1446N/5000)
private theorem w1446BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1446BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1446BasePrime31 : Nat.Prime 31 := by norm_num
private theorem w1446BasePrime83 : Nat.Prime 83 := by norm_num
private theorem w1446BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1446BasePrime109 : Nat.Prime 109 := by norm_num
private theorem w1446BasePrime1777 : Nat.Prime 1777 := by norm_num
private theorem w1446BasePrime10072037 : Nat.Prime 10072037 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(13,1),(109,1),(1777,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1446BasePrime2 | exact w1446BasePrime13 | exact w1446BasePrime109 | exact w1446BasePrime1777
  · decide +kernel
private theorem w1446BasePrime259153512011 : Nat.Prime 259153512011 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(5,1),(31,1),(83,1),(10072037,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1446BasePrime2 | exact w1446BasePrime5 | exact w1446BasePrime31 | exact w1446BasePrime83 | exact w1446BasePrime10072037
  · decide +kernel
theorem w1446PrimeP : w1446P.Prime := w1446BasePrime259153512011
theorem w1446PrimeQ : w1446Q.Prime :=
  prime_power_pocklington_fast w1446P 308 w1446Q 2 w1446PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1446Window : intervalExcluded (w1446N+1) w1446U :=
  prime_power_adjacent_window w1446P 307 w1446Q w1446N w1446U 16 2
    w1446PrimeP w1446PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1446Complete : intervalExcluded 2 w1446U :=
  intervalExcluded_join _ _ _ _ w1445Complete w1446Window (by decide +kernel)
theorem gap_at_least_three_w1446 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1446U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1446Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1446PrimeQ
#print axioms w1446Window
#print axioms gap_at_least_three_w1446
end Erdos287
