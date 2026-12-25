module
public import W521
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w522P : Nat := 19965787
def w522H : Nat := w522P^458
def w522N : Nat := 4*w522H
def w522Q : Nat := w522N+1
def w522U : Nat := 13590*(w522N/5000)
private theorem w522BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w522BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w522BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w522BasePrime195743 : Nat.Prime 195743 := by norm_num
private theorem w522BasePrime19965787 : Nat.Prime 19965787 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(17,1),(195743,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w522BasePrime2 | exact w522BasePrime3 | exact w522BasePrime17 | exact w522BasePrime195743
  · decide +kernel
theorem w522PrimeP : w522P.Prime := w522BasePrime19965787
theorem w522PrimeQ : w522Q.Prime :=
  prime_power_pocklington_fast w522P 458 w522Q 2 w522PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w522Window : intervalExcluded (w522N+1) w522U :=
  prime_power_adjacent_window w522P 457 w522Q w522N w522U 10 2
    w522PrimeP w522PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w522Complete : intervalExcluded 2 w522U :=
  intervalExcluded_join _ _ _ _ w521Complete w522Window (by decide +kernel)
theorem gap_at_least_three_w522 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w522U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w522Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w522PrimeQ
#print axioms w522Window
#print axioms gap_at_least_three_w522
end Erdos287
