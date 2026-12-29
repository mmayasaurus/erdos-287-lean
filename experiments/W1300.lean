module
public import W1299
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w1300P : Nat := 8365636714663
def w1300H : Nat := w1300P^270
def w1300N : Nat := 4*w1300H
def w1300Q : Nat := w1300N+1
def w1300U : Nat := 13590*(w1300N/5000)
private theorem w1300BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w1300BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w1300BasePrime395023 : Nat.Prime 395023 := by norm_num
private theorem w1300BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w1300BasePrime42019 : Nat.Prime 42019 := by norm_num
private theorem w1300BasePrime1176533 : Nat.Prime 1176533 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(7,1),(42019,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w1300BasePrime2 | exact w1300BasePrime7 | exact w1300BasePrime42019
  · decide +kernel
private theorem w1300BasePrime8365636714663 : Nat.Prime 8365636714663 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(395023,1),(1176533,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w1300BasePrime2 | exact w1300BasePrime3 | exact w1300BasePrime395023 | exact w1300BasePrime1176533
  · decide +kernel
theorem w1300PrimeP : w1300P.Prime := w1300BasePrime8365636714663
theorem w1300PrimeQ : w1300Q.Prime :=
  prime_power_pocklington_fast w1300P 270 w1300Q 2 w1300PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w1300Window : intervalExcluded (w1300N+1) w1300U :=
  prime_power_adjacent_window w1300P 269 w1300Q w1300N w1300U 10 2
    w1300PrimeP w1300PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w1300Complete : intervalExcluded 2 w1300U :=
  intervalExcluded_join _ _ _ _ w1299Complete w1300Window (by decide +kernel)
theorem gap_at_least_three_w1300 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w1300U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w1300Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w1300PrimeQ
#print axioms w1300Window
#print axioms gap_at_least_three_w1300
end Erdos287
