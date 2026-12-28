module
public import W1129
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1130P : Nat := 32561923918169
def w1130H : Nat := w1130P^256
def w1130N : Nat := 6*w1130H
def w1130Q : Nat := w1130N+1
def w1130U : Nat := 13590*(w1130N/5000)
private theorem w1130BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1130BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1130BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1130BasePrime317 : Nat.Prime 317 := by norm_num
private theorem w1130BasePrime1607 : Nat.Prime 1607 := by norm_num
private theorem w1130BasePrime26111 : Nat.Prime 26111 := by norm_num
private theorem w1130BasePrime239425911163 : Nat.Prime 239425911163 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(317,1),(1607,1),(26111,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1130BasePrime2 | exact w1130BasePrime3 | exact w1130BasePrime317 | exact w1130BasePrime1607 | exact w1130BasePrime26111
  · decide +kernel
private theorem w1130BasePrime32561923918169 : Nat.Prime 32561923918169 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,3),(17,1),(239425911163,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1130BasePrime2 | exact w1130BasePrime17 | exact w1130BasePrime239425911163
  · decide +kernel
theorem w1130PrimeP : w1130P.Prime := w1130BasePrime32561923918169
theorem w1130PrimeQ : w1130Q.Prime :=
  prime_power_pocklington_fast w1130P 256 w1130Q 2 w1130PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1130Window : intervalExcluded (w1130N+1) w1130U :=
  prime_power_adjacent_window w1130P 255 w1130Q w1130N w1130U 16 2
    w1130PrimeP w1130PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1130Complete : intervalExcluded 2 w1130U :=
  intervalExcluded_join _ _ _ _ w1129Complete w1130Window (by decide +kernel)
theorem gap_at_least_three_w1130 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1130U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1130Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1130PrimeQ
#print axioms w1130Window
#print axioms gap_at_least_three_w1130
end Erdos287
