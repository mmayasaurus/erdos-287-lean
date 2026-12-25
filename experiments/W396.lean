module
public import W395
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w396P : Nat := 1599999043
def w396H : Nat := w396P^361
def w396N : Nat := 4*w396H
def w396Q : Nat := w396N+1
def w396U : Nat := 13590*(w396N/5000)
private theorem w396BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w396BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w396BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w396BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w396BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w396BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w396BasePrime37 : Nat.Prime 37 := by norm_num
private theorem w396BasePrime2564101 : Nat.Prime 2564101 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=10) (factorization:=[(2,2),(3,2),(5,2),(7,1),(11,1),(37,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact w396BasePrime2 | exact w396BasePrime3 | exact w396BasePrime5 | exact w396BasePrime7 | exact w396BasePrime11 | exact w396BasePrime37
  · decide +kernel
private theorem w396BasePrime133333253 : Nat.Prime 133333253 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(13,1),(2564101,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w396BasePrime2 | exact w396BasePrime13 | exact w396BasePrime2564101
  · decide +kernel
private theorem w396BasePrime266666507 : Nat.Prime 266666507 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(133333253,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl <;> first | exact w396BasePrime2 | exact w396BasePrime133333253
  · decide +kernel
private theorem w396BasePrime1599999043 : Nat.Prime 1599999043 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,1),(266666507,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w396BasePrime2 | exact w396BasePrime3 | exact w396BasePrime266666507
  · decide +kernel
theorem w396PrimeP : w396P.Prime := w396BasePrime1599999043
theorem w396PrimeQ : w396Q.Prime :=
  prime_power_pocklington_fast w396P 361 w396Q 2 w396PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w396Window : intervalExcluded (w396N+1) w396U :=
  prime_power_adjacent_window w396P 360 w396Q w396N w396U 10 2
    w396PrimeP w396PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w396Complete : intervalExcluded 2 w396U :=
  intervalExcluded_join _ _ _ _ w395Complete w396Window (by decide +kernel)
theorem gap_at_least_three_w396 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w396U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w396Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w396PrimeQ
#print axioms w396Window
#print axioms gap_at_least_three_w396
end Erdos287
