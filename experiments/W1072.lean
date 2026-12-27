module
public import W1071
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1072P : Nat := 26173471411
def w1072H : Nat := w1072P^331
def w1072N : Nat := 6*w1072H
def w1072Q : Nat := w1072N+1
def w1072U : Nat := 13590*(w1072N/5000)
private theorem w1072BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1072BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1072BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1072BasePrime2351 : Nat.Prime 2351 := by norm_num
private theorem w1072BasePrime41233 : Nat.Prime 41233 := by norm_num
private theorem w1072BasePrime26173471411 : Nat.Prime 26173471411 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=12) (factorization:=[(2,1),(3,3),(5,1),(2351,1),(41233,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1072BasePrime2 | exact w1072BasePrime3 | exact w1072BasePrime5 | exact w1072BasePrime2351 | exact w1072BasePrime41233
  · decide +kernel
theorem w1072PrimeP : w1072P.Prime := w1072BasePrime26173471411
theorem w1072PrimeQ : w1072Q.Prime :=
  prime_power_pocklington_fast w1072P 331 w1072Q 2 w1072PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1072Window : intervalExcluded (w1072N+1) w1072U :=
  prime_power_adjacent_window w1072P 330 w1072Q w1072N w1072U 16 2
    w1072PrimeP w1072PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1072Complete : intervalExcluded 2 w1072U :=
  intervalExcluded_join _ _ _ _ w1071Complete w1072Window (by decide +kernel)
theorem gap_at_least_three_w1072 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1072U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1072Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1072PrimeQ
#print axioms w1072Window
#print axioms gap_at_least_three_w1072
end Erdos287
