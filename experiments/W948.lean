module
public import W947
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w948P : Nat := 285935999
def w948H : Nat := w948P^405
def w948N : Nat := 2*w948H
def w948Q : Nat := w948N+1
def w948U : Nat := 13590*(w948N/5000)
private theorem w948BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w948BasePrime29 : Nat.Prime 29 := by norm_num
private theorem w948BasePrime641 : Nat.Prime 641 := by norm_num
private theorem w948BasePrime7691 : Nat.Prime 7691 := by norm_num
private theorem w948BasePrime285935999 : Nat.Prime 285935999 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=13) (factorization:=[(2,1),(29,1),(641,1),(7691,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w948BasePrime2 | exact w948BasePrime29 | exact w948BasePrime641 | exact w948BasePrime7691
  · decide +kernel
theorem w948PrimeP : w948P.Prime := w948BasePrime285935999
theorem w948PrimeQ : w948Q.Prime :=
  prime_power_pocklington_fast w948P 405 w948Q 2 w948PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w948Window : intervalExcluded (w948N+1) w948U :=
  prime_power_adjacent_window w948P 404 w948Q w948N w948U 5 2
    w948PrimeP w948PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w948Complete : intervalExcluded 2 w948U :=
  intervalExcluded_join _ _ _ _ w947Complete w948Window (by decide +kernel)
theorem gap_at_least_three_w948 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w948U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w948Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w948PrimeQ
#print axioms w948Window
#print axioms gap_at_least_three_w948
end Erdos287
