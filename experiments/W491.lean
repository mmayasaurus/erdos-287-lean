module
public import W490
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w491P : Nat := 10000139
def w491H : Nat := w491P^477
def w491N : Nat := 2*w491H
def w491Q : Nat := w491N+1
def w491U : Nat := 13590*(w491N/5000)
private theorem w491BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w491BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w491BasePrime337 : Nat.Prime 337 := by norm_num
private theorem w491BasePrime401 : Nat.Prime 401 := by norm_num
private theorem w491BasePrime10000139 : Nat.Prime 10000139 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(37,1),(337,1),(401,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w491BasePrime2 | exact w491BasePrime37 | exact w491BasePrime337 | exact w491BasePrime401
  · decide +kernel
theorem w491PrimeP : w491P.Prime := w491BasePrime10000139
theorem w491PrimeQ : w491Q.Prime :=
  prime_power_pocklington_fast w491P 477 w491Q 2 w491PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w491Window : intervalExcluded (w491N+1) w491U :=
  prime_power_adjacent_window w491P 476 w491Q w491N w491U 5 2
    w491PrimeP w491PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w491Complete : intervalExcluded 2 w491U :=
  intervalExcluded_join _ _ _ _ w490Complete w491Window (by decide +kernel)
theorem gap_at_least_three_w491 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w491U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w491Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w491PrimeQ
#print axioms w491Window
#print axioms gap_at_least_three_w491
end Erdos287
