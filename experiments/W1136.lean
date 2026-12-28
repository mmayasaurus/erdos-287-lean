module
public import W1135
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1136P : Nat := 783814414129
def w1136H : Nat := w1136P^291
def w1136N : Nat := 4*w1136H
def w1136Q : Nat := w1136N+1
def w1136U : Nat := 13590*(w1136N/5000)
private theorem w1136BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1136BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1136BasePrime10099 : Nat.Prime 10099 := by norm_num
private theorem w1136BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1136BasePrime19 : Nat.Prime 19 := by norm_num
private theorem w1136BasePrime2503 : Nat.Prime 2503 := by norm_num
private theorem w1136BasePrime1616939 : Nat.Prime 1616939 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(17,1),(19,1),(2503,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1136BasePrime2 | exact w1136BasePrime17 | exact w1136BasePrime19 | exact w1136BasePrime2503
  · decide +kernel
private theorem w1136BasePrime783814414129 : Nat.Prime 783814414129 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,4),(3,1),(10099,1),(1616939,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1136BasePrime2 | exact w1136BasePrime3 | exact w1136BasePrime10099 | exact w1136BasePrime1616939
  · decide +kernel
theorem w1136PrimeP : w1136P.Prime := w1136BasePrime783814414129
theorem w1136PrimeQ : w1136Q.Prime :=
  prime_power_pocklington_fast w1136P 291 w1136Q 2 w1136PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1136Window : intervalExcluded (w1136N+1) w1136U :=
  prime_power_adjacent_window w1136P 290 w1136Q w1136N w1136U 10 2
    w1136PrimeP w1136PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1136Complete : intervalExcluded 2 w1136U :=
  intervalExcluded_join _ _ _ _ w1135Complete w1136Window (by decide +kernel)
theorem gap_at_least_three_w1136 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1136U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1136Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1136PrimeQ
#print axioms w1136Window
#print axioms gap_at_least_three_w1136
end Erdos287
