module
public import W724
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w725P : Nat := 11467081
def w725H : Nat := w725P^479
def w725N : Nat := 6*w725H
def w725Q : Nat := w725N+1
def w725U : Nat := 13590*(w725N/5000)
private theorem w725BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w725BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w725BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w725BasePrime53 : Nat.Prime 53 := by norm_num
private theorem w725BasePrime601 : Nat.Prime 601 := by norm_num
private theorem w725BasePrime11467081 : Nat.Prime 11467081 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=7) (factorization:=[(2,3),(3,2),(5,1),(53,1),(601,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w725BasePrime2 | exact w725BasePrime3 | exact w725BasePrime5 | exact w725BasePrime53 | exact w725BasePrime601
  · decide +kernel
theorem w725PrimeP : w725P.Prime := w725BasePrime11467081
theorem w725PrimeQ : w725Q.Prime :=
  prime_power_pocklington_fast w725P 479 w725Q 2 w725PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w725Window : intervalExcluded (w725N+1) w725U :=
  prime_power_adjacent_window w725P 478 w725Q w725N w725U 16 2
    w725PrimeP w725PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w725Complete : intervalExcluded 2 w725U :=
  intervalExcluded_join _ _ _ _ w724Complete w725Window (by decide +kernel)
theorem gap_at_least_three_w725 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w725U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w725Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w725PrimeQ
#print axioms w725Window
#print axioms gap_at_least_three_w725
end Erdos287
