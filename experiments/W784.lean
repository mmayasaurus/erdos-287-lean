module
public import W783
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w784P : Nat := 19694029
def w784H : Nat := w784P^465
def w784N : Nat := 4*w784H
def w784Q : Nat := w784N+1
def w784U : Nat := 13590*(w784N/5000)
private theorem w784BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w784BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w784BasePrime269 : Nat.Prime 269 := by norm_num
private theorem w784BasePrime6101 : Nat.Prime 6101 := by norm_num
private theorem w784BasePrime19694029 : Nat.Prime 19694029 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(269,1),(6101,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w784BasePrime2 | exact w784BasePrime3 | exact w784BasePrime269 | exact w784BasePrime6101
  · decide +kernel
theorem w784PrimeP : w784P.Prime := w784BasePrime19694029
theorem w784PrimeQ : w784Q.Prime :=
  prime_power_pocklington_fast w784P 465 w784Q 2 w784PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w784Window : intervalExcluded (w784N+1) w784U :=
  prime_power_adjacent_window w784P 464 w784Q w784N w784U 10 2
    w784PrimeP w784PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w784Complete : intervalExcluded 2 w784U :=
  intervalExcluded_join _ _ _ _ w783Complete w784Window (by decide +kernel)
theorem gap_at_least_three_w784 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w784U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w784Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w784PrimeQ
#print axioms w784Window
#print axioms gap_at_least_three_w784
end Erdos287
