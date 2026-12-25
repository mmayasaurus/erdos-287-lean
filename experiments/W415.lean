module
public import W414
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w415P : Nat := 1543938103
def w415H : Nat := w415P^362
def w415N : Nat := 4*w415H
def w415Q : Nat := w415N+1
def w415U : Nat := 13590*(w415N/5000)
private theorem w415BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w415BasePrime3 : Nat.Prime 3 := by norm_num
private theorem w415BasePrime7 : Nat.Prime 7 := by norm_num
private theorem w415BasePrime17 : Nat.Prime 17 := by norm_num
private theorem w415BasePrime47 : Nat.Prime 47 := by norm_num
private theorem w415BasePrime71 : Nat.Prime 71 := by norm_num
private theorem w415BasePrime1021123 : Nat.Prime 1021123 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,1),(3,2),(17,1),(47,1),(71,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w415BasePrime2 | exact w415BasePrime3 | exact w415BasePrime17 | exact w415BasePrime47 | exact w415BasePrime71
  · decide +kernel
private theorem w415BasePrime12253477 : Nat.Prime 12253477 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=2) (factorization:=[(2,2),(3,1),(1021123,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl <;> first | exact w415BasePrime2 | exact w415BasePrime3 | exact w415BasePrime1021123
  · decide +kernel
private theorem w415BasePrime1543938103 : Nat.Prime 1543938103 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,1),(3,2),(7,1),(12253477,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w415BasePrime2 | exact w415BasePrime3 | exact w415BasePrime7 | exact w415BasePrime12253477
  · decide +kernel
theorem w415PrimeP : w415P.Prime := w415BasePrime1543938103
theorem w415PrimeQ : w415Q.Prime :=
  prime_power_pocklington_fast w415P 362 w415Q 2 w415PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w415Window : intervalExcluded (w415N+1) w415U :=
  prime_power_adjacent_window w415P 361 w415Q w415N w415U 10 2
    w415PrimeP w415PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w415Complete : intervalExcluded 2 w415U :=
  intervalExcluded_join _ _ _ _ w414Complete w415Window (by decide +kernel)
theorem gap_at_least_three_w415 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w415U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w415Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w415PrimeQ
#print axioms w415Window
#print axioms gap_at_least_three_w415
end Erdos287
