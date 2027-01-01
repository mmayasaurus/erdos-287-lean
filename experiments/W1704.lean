module
public import W1703
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1704P : Nat := 2262198773
def w1704H : Nat := w1704P^381
def w1704N : Nat := 2*w1704H
def w1704Q : Nat := w1704N+1
def w1704U : Nat := 13590*(w1704N/5000)
private theorem w1704BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1704BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1704BasePrime337 : Nat.Prime 337 := by norm_num
private theorem w1704BasePrime98717 : Nat.Prime 98717 := by norm_num
private theorem w1704BasePrime2262198773 : Nat.Prime 2262198773 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(17,1),(337,1),(98717,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1704BasePrime2 | exact w1704BasePrime17 | exact w1704BasePrime337 | exact w1704BasePrime98717
  · decide +kernel
theorem w1704PrimeP : w1704P.Prime := w1704BasePrime2262198773
theorem w1704PrimeQ : w1704Q.Prime :=
  prime_power_pocklington_fast w1704P 381 w1704Q 2 w1704PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1704Window : intervalExcluded (w1704N+1) w1704U :=
  prime_power_adjacent_window w1704P 380 w1704Q w1704N w1704U 5 2
    w1704PrimeP w1704PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1704Complete : intervalExcluded 2 w1704U :=
  intervalExcluded_join _ _ _ _ w1703Complete w1704Window (by decide +kernel)
theorem gap_at_least_three_w1704 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1704U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1704Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1704PrimeQ
#print axioms w1704Window
#print axioms gap_at_least_three_w1704
end Erdos287
