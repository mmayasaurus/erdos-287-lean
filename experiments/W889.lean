module
public import W888
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w889P : Nat := 13336925263
def w889H : Nat := w889P^337
def w889N : Nat := 4*w889H
def w889Q : Nat := w889N+1
def w889U : Nat := 13590*(w889N/5000)
private theorem w889BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w889BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w889BasePrime67 : Nat.Prime 67 := by norm_num
private theorem w889BasePrime3361 : Nat.Prime 3361 := by norm_num
private theorem w889BasePrime9871 : Nat.Prime 9871 := by norm_num
private theorem w889BasePrime13336925263 : Nat.Prime 13336925263 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,1),(67,1),(3361,1),(9871,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w889BasePrime2 | exact w889BasePrime3 | exact w889BasePrime67 | exact w889BasePrime3361 | exact w889BasePrime9871
  · decide +kernel
theorem w889PrimeP : w889P.Prime := w889BasePrime13336925263
theorem w889PrimeQ : w889Q.Prime :=
  prime_power_pocklington_fast w889P 337 w889Q 2 w889PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w889Window : intervalExcluded (w889N+1) w889U :=
  prime_power_adjacent_window w889P 336 w889Q w889N w889U 10 2
    w889PrimeP w889PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w889Complete : intervalExcluded 2 w889U :=
  intervalExcluded_join _ _ _ _ w888Complete w889Window (by decide +kernel)
theorem gap_at_least_three_w889 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w889U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w889Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w889PrimeQ
#print axioms w889Window
#print axioms gap_at_least_three_w889
end Erdos287
