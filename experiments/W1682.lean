module
public import W1681
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1682P : Nat := 378100207
def w1682H : Nat := w1682P^415
def w1682N : Nat := 4*w1682H
def w1682Q : Nat := w1682N+1
def w1682U : Nat := 13590*(w1682N/5000)
private theorem w1682BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1682BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1682BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1682BasePrime449 : Nat.Prime 449 := by norm_num
private theorem w1682BasePrime4253 : Nat.Prime 4253 := by norm_num
private theorem w1682BasePrime378100207 : Nat.Prime 378100207 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(11,1),(449,1),(4253,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1682BasePrime2 | exact w1682BasePrime3 | exact w1682BasePrime11 | exact w1682BasePrime449 | exact w1682BasePrime4253
  · decide +kernel
theorem w1682PrimeP : w1682P.Prime := w1682BasePrime378100207
theorem w1682PrimeQ : w1682Q.Prime :=
  prime_power_pocklington_fast w1682P 415 w1682Q 2 w1682PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1682Window : intervalExcluded (w1682N+1) w1682U :=
  prime_power_adjacent_window w1682P 414 w1682Q w1682N w1682U 10 2
    w1682PrimeP w1682PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1682Complete : intervalExcluded 2 w1682U :=
  intervalExcluded_join _ _ _ _ w1681Complete w1682Window (by decide +kernel)
theorem gap_at_least_three_w1682 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1682U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1682Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1682PrimeQ
#print axioms w1682Window
#print axioms gap_at_least_three_w1682
end Erdos287
