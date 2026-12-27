module
public import W906
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w907P : Nat := 9738322717
def w907H : Nat := w907P^342
def w907N : Nat := 4*w907H
def w907Q : Nat := w907N+1
def w907U : Nat := 13590*(w907N/5000)
private theorem w907BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w907BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w907BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w907BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w907BasePrime361643 : Nat.Prime 361643 := by norm_num
private theorem w907BasePrime811526893 : Nat.Prime 811526893 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,2),(3,1),(11,1),(17,1),(361643,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w907BasePrime2 | exact w907BasePrime3 | exact w907BasePrime11 | exact w907BasePrime17 | exact w907BasePrime361643
  · decide +kernel
private theorem w907BasePrime9738322717 : Nat.Prime 9738322717 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(811526893,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w907BasePrime2 | exact w907BasePrime3 | exact w907BasePrime811526893
  · decide +kernel
theorem w907PrimeP : w907P.Prime := w907BasePrime9738322717
theorem w907PrimeQ : w907Q.Prime :=
  prime_power_pocklington_fast w907P 342 w907Q 2 w907PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w907Window : intervalExcluded (w907N+1) w907U :=
  prime_power_adjacent_window w907P 341 w907Q w907N w907U 10 2
    w907PrimeP w907PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w907Complete : intervalExcluded 2 w907U :=
  intervalExcluded_join _ _ _ _ w906Complete w907Window (by decide +kernel)
theorem gap_at_least_three_w907 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w907U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w907Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w907PrimeQ
#print axioms w907Window
#print axioms gap_at_least_three_w907
end Erdos287
