module
public import W1391
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1392P : Nat := 9762544715857
def w1392H : Nat := w1392P^270
def w1392N : Nat := 4*w1392H
def w1392Q : Nat := w1392N+1
def w1392U : Nat := 13590*(w1392N/5000)
private theorem w1392BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1392BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1392BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w1392BasePrime72251 : Nat.Prime 72251 := by norm_num
private theorem w1392BasePrime76081 : Nat.Prime 76081 := by norm_num
private theorem w1392BasePrime9762544715857 : Nat.Prime 9762544715857 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,4),(3,1),(37,1),(72251,1),(76081,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1392BasePrime2 | exact w1392BasePrime3 | exact w1392BasePrime37 | exact w1392BasePrime72251 | exact w1392BasePrime76081
  · decide +kernel
theorem w1392PrimeP : w1392P.Prime := w1392BasePrime9762544715857
theorem w1392PrimeQ : w1392Q.Prime :=
  prime_power_pocklington_fast w1392P 270 w1392Q 2 w1392PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1392Window : intervalExcluded (w1392N+1) w1392U :=
  prime_power_adjacent_window w1392P 269 w1392Q w1392N w1392U 10 2
    w1392PrimeP w1392PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1392Complete : intervalExcluded 2 w1392U :=
  intervalExcluded_join _ _ _ _ w1391Complete w1392Window (by decide +kernel)
theorem gap_at_least_three_w1392 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1392U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1392Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1392PrimeQ
#print axioms w1392Window
#print axioms gap_at_least_three_w1392
end Erdos287
