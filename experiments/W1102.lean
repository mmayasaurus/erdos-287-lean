module
public import W1101
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1102P : Nat := 100072574821
def w1102H : Nat := w1102P^314
def w1102N : Nat := 6*w1102H
def w1102Q : Nat := w1102N+1
def w1102U : Nat := 13590*(w1102N/5000)
private theorem w1102BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1102BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1102BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1102BasePrime2207 : Nat.Prime 2207 := by norm_num
private theorem w1102BasePrime83969 : Nat.Prime 83969 := by norm_num
private theorem w1102BasePrime100072574821 : Nat.Prime 100072574821 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,3),(5,1),(2207,1),(83969,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1102BasePrime2 | exact w1102BasePrime3 | exact w1102BasePrime5 | exact w1102BasePrime2207 | exact w1102BasePrime83969
  · decide +kernel
theorem w1102PrimeP : w1102P.Prime := w1102BasePrime100072574821
theorem w1102PrimeQ : w1102Q.Prime :=
  prime_power_pocklington_fast w1102P 314 w1102Q 2 w1102PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1102Window : intervalExcluded (w1102N+1) w1102U :=
  prime_power_adjacent_window w1102P 313 w1102Q w1102N w1102U 16 2
    w1102PrimeP w1102PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1102Complete : intervalExcluded 2 w1102U :=
  intervalExcluded_join _ _ _ _ w1101Complete w1102Window (by decide +kernel)
theorem gap_at_least_three_w1102 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1102U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1102Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1102PrimeQ
#print axioms w1102Window
#print axioms gap_at_least_three_w1102
end Erdos287
