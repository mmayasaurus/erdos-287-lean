module
public import W1191
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1192P : Nat := 5675063
def w1192H : Nat := w1192P^514
def w1192N : Nat := 4*w1192H
def w1192Q : Nat := w1192N+1
def w1192U : Nat := 13590*(w1192N/5000)
private theorem w1192BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1192BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w1192BasePrime60373 : Nat.Prime 60373 := by norm_num
private theorem w1192BasePrime5675063 : Nat.Prime 5675063 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,1),(47,1),(60373,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1192BasePrime2 | exact w1192BasePrime47 | exact w1192BasePrime60373
  · decide +kernel
theorem w1192PrimeP : w1192P.Prime := w1192BasePrime5675063
theorem w1192PrimeQ : w1192Q.Prime :=
  prime_power_pocklington_fast w1192P 514 w1192Q 2 w1192PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1192Window : intervalExcluded (w1192N+1) w1192U :=
  prime_power_adjacent_window w1192P 513 w1192Q w1192N w1192U 10 2
    w1192PrimeP w1192PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1192Complete : intervalExcluded 2 w1192U :=
  intervalExcluded_join _ _ _ _ w1191Complete w1192Window (by decide +kernel)
theorem gap_at_least_three_w1192 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1192U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1192Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1192PrimeQ
#print axioms w1192Window
#print axioms gap_at_least_three_w1192
end Erdos287
