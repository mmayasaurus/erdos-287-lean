module
public import W1700
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1701P : Nat := 22220115745439
def w1701H : Nat := w1701P^267
def w1701N : Nat := 2*w1701H
def w1701Q : Nat := w1701N+1
def w1701U : Nat := 13590*(w1701N/5000)
private theorem w1701BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1701BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w1701BasePrime194899 : Nat.Prime 194899 := by norm_num
private theorem w1701BasePrime548117 : Nat.Prime 548117 := by norm_num
private theorem w1701BasePrime4384937 : Nat.Prime 4384937 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,3),(548117,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w1701BasePrime2 | exact w1701BasePrime548117
  · decide +kernel
private theorem w1701BasePrime22220115745439 : Nat.Prime 22220115745439 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=17) (factorization:=[(2,1),(13,1),(194899,1),(4384937,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1701BasePrime2 | exact w1701BasePrime13 | exact w1701BasePrime194899 | exact w1701BasePrime4384937
  · decide +kernel
theorem w1701PrimeP : w1701P.Prime := w1701BasePrime22220115745439
theorem w1701PrimeQ : w1701Q.Prime :=
  prime_power_pocklington_fast w1701P 267 w1701Q 2 w1701PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1701Window : intervalExcluded (w1701N+1) w1701U :=
  prime_power_adjacent_window w1701P 266 w1701Q w1701N w1701U 5 2
    w1701PrimeP w1701PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1701Complete : intervalExcluded 2 w1701U :=
  intervalExcluded_join _ _ _ _ w1700Complete w1701Window (by decide +kernel)
theorem gap_at_least_three_w1701 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1701U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1701Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1701PrimeQ
#print axioms w1701Window
#print axioms gap_at_least_three_w1701
end Erdos287
