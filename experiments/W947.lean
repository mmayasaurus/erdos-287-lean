module
public import W946
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w947P : Nat := 5013442873
def w947H : Nat := w947P^353
def w947N : Nat := 6*w947H
def w947Q : Nat := w947N+1
def w947U : Nat := 13590*(w947N/5000)
private theorem w947BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w947BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w947BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w947BasePrime59 : Nat.Prime 59 := by norm_num
private theorem w947BasePrime167 : Nat.Prime 167 := by norm_num
private theorem w947BasePrime191 : Nat.Prime 191 := by norm_num
private theorem w947BasePrime5013442873 : Nat.Prime 5013442873 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,3),(3,2),(37,1),(59,1),(167,1),(191,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w947BasePrime2 | exact w947BasePrime3 | exact w947BasePrime37 | exact w947BasePrime59 | exact w947BasePrime167 | exact w947BasePrime191
  · decide +kernel
theorem w947PrimeP : w947P.Prime := w947BasePrime5013442873
theorem w947PrimeQ : w947Q.Prime :=
  prime_power_pocklington_fast w947P 353 w947Q 2 w947PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w947Window : intervalExcluded (w947N+1) w947U :=
  prime_power_adjacent_window w947P 352 w947Q w947N w947U 16 2
    w947PrimeP w947PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w947Complete : intervalExcluded 2 w947U :=
  intervalExcluded_join _ _ _ _ w946Complete w947Window (by decide +kernel)
theorem gap_at_least_three_w947 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w947U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w947Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w947PrimeQ
#print axioms w947Window
#print axioms gap_at_least_three_w947
end Erdos287
