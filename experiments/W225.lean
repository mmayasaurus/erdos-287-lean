module
public import W224
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w225P : Nat := 1356614573711
def w225H : Nat := w225P^271
def w225N : Nat := 8*w225H
def w225Q : Nat := w225N+1
def w225U : Nat := 13590*(w225N/5000)
private theorem w225BasePrime2 : Nat.Prime 2 := by norm_num
private theorem w225BasePrime5 : Nat.Prime 5 := by norm_num
private theorem w225BasePrime11 : Nat.Prime 11 := by norm_num
private theorem w225BasePrime13 : Nat.Prime 13 := by norm_num
private theorem w225BasePrime2083 : Nat.Prime 2083 := by norm_num
private theorem w225BasePrime5693 : Nat.Prime 5693 := by norm_num
private theorem w225BasePrime12332859761 : Nat.Prime 12332859761 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=3) (factorization:=[(2,4),(5,1),(13,1),(2083,1),(5693,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> first | exact w225BasePrime2 | exact w225BasePrime5 | exact w225BasePrime13 | exact w225BasePrime2083 | exact w225BasePrime5693
  · decide +kernel
private theorem w225BasePrime1356614573711 : Nat.Prime 1356614573711 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:=11) (factorization:=[(2,1),(5,1),(11,1),(12332859761,1)])
  · intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl|rfl <;> first | exact w225BasePrime2 | exact w225BasePrime5 | exact w225BasePrime11 | exact w225BasePrime12332859761
  · decide +kernel
theorem w225PrimeP : w225P.Prime := w225BasePrime1356614573711
theorem w225PrimeQ : w225Q.Prime :=
  prime_power_pocklington_fast w225P 271 w225Q 2 w225PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w225Window : intervalExcluded (w225N+1) w225U :=
  prime_power_adjacent_window w225P 270 w225Q w225N w225U 21 2
    w225PrimeP w225PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w225Complete : intervalExcluded 2 w225U :=
  intervalExcluded_join _ _ _ _ w224Complete w225Window (by decide +kernel)
theorem gap_at_least_three_w225 (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w225U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w225Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w225PrimeQ
#print axioms w225Window
#print axioms gap_at_least_three_w225
end Erdos287
