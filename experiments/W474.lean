module
public import W473
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w474P : Nat := 2502228060121
def w474H : Nat := w474P^269
def w474N : Nat := 10*w474H
def w474Q : Nat := w474N+1
def w474U : Nat := 13590*(w474N/5000)
private theorem w474BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w474BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w474BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w474BasePrime307 : Nat.Prime 307 := by norm_num
private theorem w474BasePrime45281 : Nat.Prime 45281 := by norm_num
private theorem w474BasePrime20851900501 : Nat.Prime 20851900501 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=6) (factorization:=[(2,2),(3,1),(5,3),(307,1),(45281,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w474BasePrime2 | exact w474BasePrime3 | exact w474BasePrime5 | exact w474BasePrime307 | exact w474BasePrime45281
  · decide +kernel
private theorem w474BasePrime2502228060121 : Nat.Prime 2502228060121 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=58) (factorization:=[(2,3),(3,1),(5,1),(20851900501,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w474BasePrime2 | exact w474BasePrime3 | exact w474BasePrime5 | exact w474BasePrime20851900501
  · decide +kernel
theorem w474PrimeP : w474P.Prime := w474BasePrime2502228060121
theorem w474PrimeQ : w474Q.Prime :=
  prime_power_pocklington_fast w474P 269 w474Q 2 w474PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w474Window : intervalExcluded (w474N+1) w474U :=
  prime_power_adjacent_window w474P 268 w474Q w474N w474U 27 2
    w474PrimeP w474PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w474Complete : intervalExcluded 2 w474U :=
  intervalExcluded_join _ _ _ _ w473Complete w474Window (by decide +kernel)
theorem gap_at_least_three_w474 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w474U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w474Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w474PrimeQ
#print axioms w474Window
#print axioms gap_at_least_three_w474
end Erdos287
