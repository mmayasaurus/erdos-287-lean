module
public import W1502
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1503P : Nat := 14318564077
def w1503H : Nat := w1503P^347
def w1503N : Nat := 4*w1503H
def w1503Q : Nat := w1503N+1
def w1503U : Nat := 13590*(w1503N/5000)
private theorem w1503BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1503BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1503BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w1503BasePrime53 : Nat.Prime 53 := by norm_num
private theorem w1503BasePrime313 : Nat.Prime 313 := by norm_num
private theorem w1503BasePrime14731033 : Nat.Prime 14731033 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,1),(37,1),(53,1),(313,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1503BasePrime2 | exact w1503BasePrime3 | exact w1503BasePrime37 | exact w1503BasePrime53 | exact w1503BasePrime313
  · decide +kernel
private theorem w1503BasePrime14318564077 : Nat.Prime 14318564077 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,5),(14731033,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1503BasePrime2 | exact w1503BasePrime3 | exact w1503BasePrime14731033
  · decide +kernel
theorem w1503PrimeP : w1503P.Prime := w1503BasePrime14318564077
theorem w1503PrimeQ : w1503Q.Prime :=
  prime_power_pocklington_fast w1503P 347 w1503Q 2 w1503PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1503Window : intervalExcluded (w1503N+1) w1503U :=
  prime_power_adjacent_window w1503P 346 w1503Q w1503N w1503U 10 2
    w1503PrimeP w1503PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1503Complete : intervalExcluded 2 w1503U :=
  intervalExcluded_join _ _ _ _ w1502Complete w1503Window (by decide +kernel)
theorem gap_at_least_three_w1503 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1503U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1503Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1503PrimeQ
#print axioms w1503Window
#print axioms gap_at_least_three_w1503
end Erdos287
