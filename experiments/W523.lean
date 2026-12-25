module
public import W522
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w523P : Nat := 14436047
def w523H : Nat := w523P^467
def w523N : Nat := 6*w523H
def w523Q : Nat := w523N+1
def w523U : Nat := 13590*(w523N/5000)
private theorem w523BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w523BasePrime43 : Nat.Prime 43 := by norm_num
private theorem w523BasePrime167861 : Nat.Prime 167861 := by norm_num
private theorem w523BasePrime14436047 : Nat.Prime 14436047 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(43,1),(167861,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w523BasePrime2 | exact w523BasePrime43 | exact w523BasePrime167861
  · decide +kernel
theorem w523PrimeP : w523P.Prime := w523BasePrime14436047
theorem w523PrimeQ : w523Q.Prime :=
  prime_power_pocklington_fast w523P 467 w523Q 2 w523PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w523Window : intervalExcluded (w523N+1) w523U :=
  prime_power_adjacent_window w523P 466 w523Q w523N w523U 16 2
    w523PrimeP w523PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w523Complete : intervalExcluded 2 w523U :=
  intervalExcluded_join _ _ _ _ w522Complete w523Window (by decide +kernel)
theorem gap_at_least_three_w523 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w523U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w523Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w523PrimeQ
#print axioms w523Window
#print axioms gap_at_least_three_w523
end Erdos287
