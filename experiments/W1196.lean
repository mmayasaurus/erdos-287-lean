module
public import W1195
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1196P : Nat := 53035847912917
def w1196H : Nat := w1196P^253
def w1196N : Nat := 4*w1196H
def w1196Q : Nat := w1196N+1
def w1196U : Nat := 13590*(w1196N/5000)
private theorem w1196BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1196BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1196BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w1196BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w1196BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w1196BasePrime139 : Nat.Prime 139 := by norm_num
private theorem w1196BasePrime333397 : Nat.Prime 333397 := by norm_num
private theorem w1196BasePrime133928908871 : Nat.Prime 133928908871 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=14) (factorization:=[(2,1),(5,1),(17,2),(139,1),(333397,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w1196BasePrime2 | exact w1196BasePrime5 | exact w1196BasePrime17 | exact w1196BasePrime139 | exact w1196BasePrime333397
  · decide +kernel
private theorem w1196BasePrime53035847912917 : Nat.Prime 53035847912917 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=5) (factorization:=[(2,2),(3,2),(11,1),(133928908871,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1196BasePrime2 | exact w1196BasePrime3 | exact w1196BasePrime11 | exact w1196BasePrime133928908871
  · decide +kernel
theorem w1196PrimeP : w1196P.Prime := w1196BasePrime53035847912917
theorem w1196PrimeQ : w1196Q.Prime :=
  prime_power_pocklington_fast w1196P 253 w1196Q 2 w1196PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1196Window : intervalExcluded (w1196N+1) w1196U :=
  prime_power_adjacent_window w1196P 252 w1196Q w1196N w1196U 10 2
    w1196PrimeP w1196PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1196Complete : intervalExcluded 2 w1196U :=
  intervalExcluded_join _ _ _ _ w1195Complete w1196Window (by decide +kernel)
theorem gap_at_least_three_w1196 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1196U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1196Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1196PrimeQ
#print axioms w1196Window
#print axioms gap_at_least_three_w1196
end Erdos287
