module
public import W1103
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1104P : Nat := 31660306147
def w1104H : Nat := w1104P^329
def w1104N : Nat := 4*w1104H
def w1104Q : Nat := w1104N+1
def w1104U : Nat := 13590*(w1104N/5000)
private theorem w1104BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1104BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1104BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1104BasePrime12253 : Nat.Prime 12253 := by norm_num
private theorem w1104BasePrime20507 : Nat.Prime 20507 := by norm_num
private theorem w1104BasePrime31660306147 : Nat.Prime 31660306147 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(7,1),(12253,1),(20507,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1104BasePrime2 | exact w1104BasePrime3 | exact w1104BasePrime7 | exact w1104BasePrime12253 | exact w1104BasePrime20507
  · decide +kernel
theorem w1104PrimeP : w1104P.Prime := w1104BasePrime31660306147
theorem w1104PrimeQ : w1104Q.Prime :=
  prime_power_pocklington_fast w1104P 329 w1104Q 2 w1104PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1104Window : intervalExcluded (w1104N+1) w1104U :=
  prime_power_adjacent_window w1104P 328 w1104Q w1104N w1104U 10 2
    w1104PrimeP w1104PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1104Complete : intervalExcluded 2 w1104U :=
  intervalExcluded_join _ _ _ _ w1103Complete w1104Window (by decide +kernel)
theorem gap_at_least_three_w1104 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1104U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1104Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1104PrimeQ
#print axioms w1104Window
#print axioms gap_at_least_three_w1104
end Erdos287
