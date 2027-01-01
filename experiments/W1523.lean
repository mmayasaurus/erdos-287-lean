module
public import W1522
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1523P : Nat := 9114337
def w1523H : Nat := w1523P^507
def w1523N : Nat := 4*w1523H
def w1523Q : Nat := w1523N+1
def w1523U : Nat := 13590*(w1523N/5000)
private theorem w1523BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1523BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1523BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1523BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1523BasePrime137 : Nat.Prime 137 := by norm_num
private theorem w1523BasePrime9114337 : Nat.Prime 9114337 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,5),(3,3),(7,1),(11,1),(137,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1523BasePrime2 | exact w1523BasePrime3 | exact w1523BasePrime7 | exact w1523BasePrime11 | exact w1523BasePrime137
  · decide +kernel
theorem w1523PrimeP : w1523P.Prime := w1523BasePrime9114337
theorem w1523PrimeQ : w1523Q.Prime :=
  prime_power_pocklington_fast w1523P 507 w1523Q 2 w1523PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1523Window : intervalExcluded (w1523N+1) w1523U :=
  prime_power_adjacent_window w1523P 506 w1523Q w1523N w1523U 10 2
    w1523PrimeP w1523PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1523Complete : intervalExcluded 2 w1523U :=
  intervalExcluded_join _ _ _ _ w1522Complete w1523Window (by decide +kernel)
theorem gap_at_least_three_w1523 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1523U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1523Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1523PrimeQ
#print axioms w1523Window
#print axioms gap_at_least_three_w1523
end Erdos287
